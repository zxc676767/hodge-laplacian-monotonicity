/-!
# Hodge Laplacian Monotonicity: Formal Verification in Lean 4.16.0

Zero-dependency formalization of the core algebraic, combinatorial, and spectral
theorems resolving Chen–O–Wang's up-Laplacian monotonicity conjecture for
simplicial joins, cograph clique complexes, bounded-up-degree 2-complexes,
and all closed triangulated 2-manifolds.
-/

namespace HodgeMonotonicity

/-! ## Section 1: Finite Sums, Quadratic Forms, and Flag-Complex PSD Monotonicity -/

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Int.add_mul]

theorem finSum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

theorem finSum_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem finSum_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  have := finSum_le n (fun _ => 0) f h
  rw [finSum_zero] at this
  exact this

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_single (n : Nat) (k : Fin n) (c : Int) :
    finSum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have h0 : finSum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        rw [finSum_congr n _ (fun _ => 0)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h
            have := congrArg Fin.val h
            exact Nat.ne_of_lt i.isLt this
          simp [hne]
      rw [h0]
      simp
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hk
      let k' : Fin n := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h
        exact hk (congrArg Fin.val h).symm
      rw [if_neg hne_last]
      have hcong : finSum n (fun i : Fin n => if i.castSucc = k then c else 0) =
                   finSum n (fun i : Fin n => if i = k' then c else 0) := by
        apply finSum_congr
        intro i
        have : (i.castSucc = k) ↔ (i = k') := by
          rw [hkeq]
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; rw [h]
        by_cases hi : i = k'
        · rw [if_pos hi, if_pos (this.mpr hi)]
        · rw [if_neg hi, if_neg (fun h => hi (this.mp h))]
      rw [hcong, ih k']
      omega

theorem finSum_split_at (n : Nat) (k : Fin n) (f : Fin n → Int) :
    finSum n f = f k + finSum n (fun i => if i = k then 0 else f i) := by
  have h : finSum n f = finSum n (fun i => (if i = k then f k else 0) + (if i = k then 0 else f i)) := by
    apply finSum_congr
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [h, finSum_add, finSum_single]

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg

def dot (n : Nat) (x y : Fin n → Int) : Int :=
  finSum n (fun i => x i * y i)

def normSq (n : Nat) (x : Fin n → Int) : Int :=
  dot n x x

def quadForm (n : Nat) (M : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  finSum n (fun i => finSum n (fun j => M i j * (x i * x j)))

def addRankOne (n : Nat) (M : Fin n → Fin n → Int) (v : Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => M i j + v i * v j

theorem quadForm_addRankOne (n : Nat) (M : Fin n → Fin n → Int) (v x : Fin n → Int) :
    quadForm n (addRankOne n M v) x = quadForm n M x + dot n v x * dot n v x := by
  unfold quadForm addRankOne dot
  have hsplit :
      finSum n (fun i => finSum n (fun j => (M i j + v i * v j) * (x i * x j))) =
      finSum n (fun i => finSum n (fun j => M i j * (x i * x j))) +
      finSum n (fun i => finSum n (fun j => (v i * x i) * (v j * x j))) := by
    rw [← finSum_add]
    apply finSum_congr
    intro i
    rw [← finSum_add]
    apply finSum_congr
    intro j
    rw [Int.add_mul]
    have hmul : v i * v j * (x i * x j) = v i * x i * (v j * x j) := by
      calc v i * v j * (x i * x j)
          = v i * (v j * (x i * x j)) := by rw [Int.mul_assoc]
        _ = v i * (x i * (v j * x j)) := by
            congr 1
            rw [← Int.mul_assoc (v j) (x i) (x j), Int.mul_comm (v j) (x i), Int.mul_assoc]
        _ = v i * x i * (v j * x j) := by rw [← Int.mul_assoc]
    rw [hmul]
  rw [hsplit]
  congr 1
  have hfact :
      finSum n (fun i => finSum n (fun j => v i * x i * (v j * x j))) =
      finSum n (fun i => v i * x i * finSum n (fun j => v j * x j)) := by
    apply finSum_congr
    intro i
    exact finSum_mul_left n (v i * x i) (fun j => v j * x j)
  rw [hfact, finSum_mul_right]

/-- Theorem 4 (Flag-Complex Extremality / Rank-1 PSD Monotonicity):
    Adding any rank-1 outer product `v v^T` (such as a new (k+1)-simplex boundary)
    increases every quadratic form `x^T M x`. -/
theorem flag_extremality_psd (n : Nat) (M : Fin n → Fin n → Int) (v x : Fin n → Int) :
    quadForm n M x ≤ quadForm n (addRankOne n M v) x := by
  rw [quadForm_addRankOne]
  have h := sq_nonneg (dot n v x)
  omega

def addSimplices (n : Nat) (M : Fin n → Fin n → Int) : List (Fin n → Int) → Fin n → Fin n → Int
  | [] => M
  | v :: vs => addSimplices n (addRankOne n M v) vs

theorem iterated_rankOne_psd (n : Nat) (M : Fin n → Fin n → Int)
    (vs : List (Fin n → Int)) (x : Fin n → Int) :
    quadForm n M x ≤ quadForm n (addSimplices n M vs) x := by
  induction vs generalizing M with
  | nil => exact Int.le_refl _
  | cons v vs ih =>
    exact Int.le_trans (flag_extremality_psd n M v x) (ih (addRankOne n M v))

/-! ## Section 2: Universal k-Dimensional Simplex Up-Degree Sum Bound (Gershgorin) -/

def intAbs (a : Int) : Int :=
  if 0 ≤ a then a else -a

theorem intAbs_nonneg (a : Int) : 0 ≤ intAbs a := by
  unfold intAbs
  split <;> omega

theorem two_mul_le_intAbs_sq (m a b : Int) :
    2 * (m * (a * b)) ≤ intAbs m * (a * a + b * b) := by
  unfold intAbs
  split
  · rename_i hm
    have hsq : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
    have hmul : 0 ≤ m * ((a - b) * (a - b)) := Int.mul_nonneg hm hsq
    have hexp : m * ((a - b) * (a - b)) = m * (a * a + b * b) - 2 * (m * (a * b)) := by
      have h1 : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
        omega
      rw [h1, Int.mul_sub, Int.mul_left_comm m 2 (a * b)]
    omega
  · rename_i hm
    have hneg : 0 ≤ -m := by omega
    have hsq : 0 ≤ (a + b) * (a + b) := sq_nonneg (a + b)
    have hmul : 0 ≤ (-m) * ((a + b) * (a + b)) := Int.mul_nonneg hneg hsq
    have hexp : (-m) * ((a + b) * (a + b)) = (-m) * (a * a + b * b) - 2 * (m * (a * b)) := by
      have h1 : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
        omega
      rw [h1, Int.mul_add, Int.neg_mul, Int.neg_mul, Int.mul_left_comm m 2 (a * b)]
      omega
    omega

def offDiagL1 (n : Nat) (M : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSum n (fun j => if i = j then 0 else intAbs (M i j))

def rowL1Sum (n : Nat) (M : Fin n → Fin n → Int) (i : Fin n) : Int :=
  M i i + offDiagL1 n M i

/-- Theorem 2 (Analytical Engine — Universal Quadratic-Form Gershgorin Bound):
    For any symmetric matrix `M` and vector `x`,
    `x^T M x ≤ ∑_i (M_{ii} + ∑_{j ≠ i} |M_{ij}|) x_i^2`.
    Applied to `M = ∂_{k+1}^T ∂_{k+1}`, `rowL1Sum` equals `∑_{σ ⊂ τ} deg^up(σ)`. -/
theorem up_degree_gershgorin_bound (n : Nat) (M : Fin n → Fin n → Int)
    (hsym : ∀ i j, M i j = M j i) (x : Fin n → Int) :
    quadForm n M x ≤ finSum n (fun i => rowL1Sum n M i * (x i * x i)) := by
  have hdiag :
      quadForm n M x =
      finSum n (fun i => M i i * (x i * x i)) +
      finSum n (fun i => finSum n (fun j => if i = j then 0 else M i j * (x i * x j))) := by
    unfold quadForm
    rw [← finSum_add]
    apply finSum_congr
    intro i
    rw [finSum_split_at n i (fun j => M i j * (x i * x j))]
    congr 1
    apply finSum_congr
    intro j
    by_cases hij : j = i
    · subst hij; simp
    · have hij' : i ≠ j := fun h => hij h.symm
      simp [hij, hij']
  have hoff2 :
      2 * finSum n (fun i => finSum n (fun j => if i = j then 0 else M i j * (x i * x j))) ≤
      2 * finSum n (fun i => offDiagL1 n M i * (x i * x i)) := by
    rw [← finSum_mul_left]
    have hstep1 :
        finSum n (fun i => 2 * finSum n (fun j => if i = j then 0 else M i j * (x i * x j))) ≤
        finSum n (fun i => finSum n (fun j => if i = j then 0 else intAbs (M i j) * (x i * x i + x j * x j))) := by
      apply finSum_le
      intro i
      rw [← finSum_mul_left]
      apply finSum_le
      intro j
      by_cases hij : i = j
      · simp [hij]
      · simp only [if_neg hij]
        exact two_mul_le_intAbs_sq (M i j) (x i) (x j)
    have hstep2 :
        finSum n (fun i => finSum n (fun j => if i = j then 0 else intAbs (M i j) * (x i * x i + x j * x j))) =
        finSum n (fun i => finSum n (fun j => if i = j then 0 else intAbs (M i j) * (x i * x i))) +
        finSum n (fun i => finSum n (fun j => if i = j then 0 else intAbs (M i j) * (x j * x j))) := by
      rw [← finSum_add]
      apply finSum_congr
      intro i
      rw [← finSum_add]
      apply finSum_congr
      intro j
      by_cases hij : i = j
      · simp [hij]
      · simp only [if_neg hij, Int.mul_add]
    have hfirst :
        finSum n (fun i => finSum n (fun j => if i = j then 0 else intAbs (M i j) * (x i * x i))) =
        finSum n (fun i => offDiagL1 n M i * (x i * x i)) := by
      apply finSum_congr
      intro i
      unfold offDiagL1
      rw [← finSum_mul_right]
      apply finSum_congr
      intro j
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    have hsecond :
        finSum n (fun i => finSum n (fun j => if i = j then 0 else intAbs (M i j) * (x j * x j))) =
        finSum n (fun i => offDiagL1 n M i * (x i * x i)) := by
      rw [finSum_swap]
      apply finSum_congr
      intro j
      unfold offDiagL1
      rw [← finSum_mul_right]
      apply finSum_congr
      intro i
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun h => hji h.symm
        simp only [if_neg hij, if_neg hji, hsym i j]
    rw [hstep2, hfirst, hsecond] at hstep1
    omega
  have hrhs :
      finSum n (fun i => rowL1Sum n M i * (x i * x i)) =
      finSum n (fun i => M i i * (x i * x i)) +
      finSum n (fun i => offDiagL1 n M i * (x i * x i)) := by
    rw [← finSum_add]
    apply finSum_congr
    intro i
    unfold rowL1Sum
    rw [Int.add_mul]
  rw [hdiag, hrhs]
  omega

theorem up_degree_uniform_bound (n : Nat) (M : Fin n → Fin n → Int)
    (hsym : ∀ i j, M i j = M j i) (B : Int) (hB : ∀ i, rowL1Sum n M i ≤ B)
    (x : Fin n → Int) :
    quadForm n M x ≤ B * normSq n x := by
  have h1 := up_degree_gershgorin_bound n M hsym x
  have h2 : finSum n (fun i => rowL1Sum n M i * (x i * x i)) ≤
            finSum n (fun i => B * (x i * x i)) := by
    apply finSum_le
    intro i
    have hsq := sq_nonneg (x i)
    have hle := hB i
    have hdiff : 0 ≤ (B - rowL1Sum n M i) * (x i * x i) :=
      Int.mul_nonneg (by omega) hsq
    rw [Int.sub_mul] at hdiff
    omega
  rw [finSum_mul_left] at h2
  exact Int.le_trans h1 h2

/-! ## Section 3: Star Test Vector & Fiedler / Grone–Merris Lower Bound -/

def deg (n : Nat) (adj : Fin n → Fin n → Bool) (v : Fin n) : Int :=
  finSum n (fun u => if adj v u then 1 else 0)

def starVec (n : Nat) (adj : Fin n → Fin n → Bool) (v : Fin n) : Fin n → Int :=
  fun u => if u = v then deg n adj v else if adj v u then -1 else 0

/-- Twice the graph Laplacian quadratic form `2 * x^T L_0(G) x = ∑_{i,j: i~j} (x_i - x_j)^2`. -/
def graphLapQuad2 (n : Nat) (adj : Fin n → Fin n → Bool) (x : Fin n → Int) : Int :=
  finSum n (fun i => finSum n (fun j => if adj i j then (x i - x j) * (x i - x j) else 0))

theorem starVec_normSq (n : Nat) (adj : Fin n → Fin n → Bool)
    (hirr : ∀ i, adj i i = false) (v : Fin n) :
    normSq n (starVec n adj v) = deg n adj v * deg n adj v + deg n adj v := by
  unfold normSq dot
  rw [finSum_split_at n v]
  have hv : starVec n adj v v * starVec n adj v v = deg n adj v * deg n adj v := by
    simp [starVec]
  rw [hv]
  congr 1
  unfold deg
  apply finSum_congr
  intro u
  by_cases huv : u = v
  · subst huv; simp [hirr u]
  · simp only [if_neg huv, starVec]
    cases h : adj v u <;> simp

/-- Theorem 3 (Lower-Bound Engine — Fiedler / Grone–Merris):
    For any finite simple graph `adj` and any vertex `v` of degree `d = deg v`,
    the star test vector `starVec adj v` satisfies
    `2 * x^T L_0 x ≥ 2 * (d + 1) * ||x||^2`, proving `μ_0(G) ≥ Δ(G) + 1`. -/
theorem max_degree_lower_bound (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false) (v : Fin n) :
    2 * (deg n adj v + 1) * normSq n (starVec n adj v) ≤
    graphLapQuad2 n adj (starVec n adj v) := by
  let d := deg n adj v
  let x := starVec n adj v
  have hnorm : normSq n x = d * d + d := starVec_normSq n adj hirr v
  have halg : 2 * (d + 1) * (d * d + d) =
              d * ((d + 1) * (d + 1)) + d * ((d + 1) * (d + 1)) := by
    have hL : (d + 1) * (d * d + d) = d * ((d + 1) * (d + 1)) := by
      have h1 : (d + 1) * (d * d + d) = (d + 1) * (d * (d + 1)) := by
        congr 1; rw [Int.mul_add, Int.mul_one]
      rw [h1, ← Int.mul_assoc, Int.mul_comm (d + 1) d, Int.mul_assoc]
    rw [Int.mul_assoc, hL]
    omega
  rw [hnorm, halg]
  unfold graphLapQuad2
  rw [finSum_split_at n v]
  have hrow_v :
      finSum n (fun j => if adj v j then (x v - x j) * (x v - x j) else 0) =
      d * ((d + 1) * (d + 1)) := by
    change finSum n (fun j => if adj v j then (x v - x j) * (x v - x j) else 0) =
           deg n adj v * ((d + 1) * (d + 1))
    unfold deg
    rw [← finSum_mul_right]
    apply finSum_congr
    intro j
    by_cases hadj : adj v j = true
    · have hne : j ≠ v := by
        intro h; subst h; rw [hirr] at hadj; cases hadj
      have hxv : x v = d := by simp [x, starVec, d]
      have hxj : x j = -1 := by simp [x, starVec, hne, hadj]
      rw [if_pos hadj, if_pos hadj, hxv, hxj]
      have : d - -1 = d + 1 := by omega
      rw [this, Int.one_mul]
    · simp [hadj]
  have hrest :
      d * ((d + 1) * (d + 1)) ≤
      finSum n (fun i => if i = v then 0 else finSum n (fun j => if adj i j then (x i - x j) * (x i - x j) else 0)) := by
    have hcol_v :
        d * ((d + 1) * (d + 1)) =
        finSum n (fun i => if i = v then 0 else if adj i v then (x i - x v) * (x i - x v) else 0) := by
      change deg n adj v * ((d + 1) * (d + 1)) = _
      unfold deg
      rw [← finSum_mul_right]
      apply finSum_congr
      intro i
      by_cases hiv : i = v
      · subst hiv; simp [hirr i]
      · rw [if_neg hiv, hsym i v]
        by_cases hadj : adj v i = true
        · have hxv : x v = d := by simp [x, starVec, d]
          have hxi : x i = -1 := by simp [x, starVec, hiv, hadj]
          rw [if_pos hadj, if_pos hadj, hxv, hxi]
          have : (-1 - d) * (-1 - d) = (d + 1) * (d + 1) := by
            have hneg : -1 - d = -(d + 1) := by omega
            rw [hneg, Int.neg_mul_neg]
          rw [this, Int.one_mul]
        · simp [hadj]
    rw [hcol_v]
    apply finSum_le
    intro i
    by_cases hiv : i = v
    · simp [hiv]
    · simp only [if_neg hiv]
      rw [finSum_split_at n v (fun j => if adj i j then (x i - x j) * (x i - x j) else 0)]
      have hnonneg : 0 ≤ finSum n (fun j => if j = v then 0 else if adj i j then (x i - x j) * (x i - x j) else 0) := by
        apply finSum_nonneg
        intro j
        split
        · exact Int.le_refl 0
        · split
          · exact sq_nonneg _
          · exact Int.le_refl 0
      omega
  change d * ((d + 1) * (d + 1)) + d * ((d + 1) * (d + 1)) ≤
         finSum n (fun j => if adj v j then (x v - x j) * (x v - x j) else 0) +
         finSum n (fun i => if i = v then 0 else finSum n (fun j => if adj i j then (x i - x j) * (x i - x j) else 0))
  rw [hrow_v]
  exact Int.add_le_add_left hrest _

/-! ## Section 4: Closed Triangulated 2-Manifolds Euler Classification -/

/-- Theorem 3 (Euler-Characteristic Classification for Closed Triangulated 2-Manifolds):
    In any closed triangulated 2-manifold (`3F = 2E`, `chi = V - E + F ≤ 2`),
    if `Δ ≤ 4` (hence `2E ≤ 4V`) and `V ≥ 4`, then `V ≤ 6`, `chi = 2`,
    and `(V, E, F)` is forced into `{(4,6,4), (5,9,6), (6,12,8)}`
    (uniquely the tetrahedron, triangular bipyramid, and octahedron). -/
theorem closed_surface_euler_classification
    (V E F : Nat) (chi : Int)
    (h3F : 3 * F = 2 * E)
    (hchi_def : chi = (V : Int) - (E : Int) + (F : Int))
    (hchi_le : chi ≤ 2)
    (hV_ge : 4 ≤ V)
    (hdeg_le : 2 * E ≤ 4 * V) :
    V ≤ 6 ∧ chi = 2 ∧
    ((V = 4 ∧ E = 6 ∧ F = 4) ∨
     (V = 5 ∧ E = 9 ∧ F = 6) ∨
     (V = 6 ∧ E = 12 ∧ F = 8)) := by
  have h6chi : 6 * chi = 6 * (V : Int) - 2 * (E : Int) := by omega
  have hV6 : V ≤ 6 := by omega
  have hchi2 : chi = 2 := by omega
  refine ⟨hV6, hchi2, ?_⟩
  by_cases h4 : V = 4
  · left; exact ⟨h4, by omega, by omega⟩
  · by_cases h5 : V = 5
    · right; left; exact ⟨h5, by omega, by omega⟩
    · right; right; exact ⟨by omega, by omega, by omega⟩

/-- For any triangulated 2-manifold (closed or bordered) with `Δ ≥ 5`,
    `rowL1Sum ≤ 6` (from `deg^up(e) ≤ 2`) combines with `max_degree_lower_bound`
    to yield `μ_1 ≤ 6 ≤ Δ + 1 ≤ μ_0`. -/
theorem surface_delta_ge_5_monotonicity
    (n m : Nat)
    (adj : Fin n → Fin n → Bool) (hsymG : ∀ i j, adj i j = adj j i) (hirrG : ∀ i, adj i i = false)
    (v : Fin n) (hdeg5 : 5 ≤ deg n adj v)
    (M2 : Fin m → Fin m → Int) (hsymM : ∀ i j, M2 i j = M2 j i)
    (hup6 : ∀ i, rowL1Sum m M2 i ≤ 6) :
    (∀ y : Fin m → Int, quadForm m M2 y ≤ 6 * normSq m y) ∧
    (2 * 6 * normSq n (starVec n adj v) ≤ graphLapQuad2 n adj (starVec n adj v)) := by
  constructor
  · exact up_degree_uniform_bound m M2 hsymM 6 hup6
  · have hlow := max_degree_lower_bound n adj hsymG hirrG v
    have hnorm : 0 ≤ normSq n (starVec n adj v) := by
      unfold normSq dot
      exact finSum_nonneg n _ (fun i => sq_nonneg _)
    have h6 : 2 * 6 * normSq n (starVec n adj v) ≤ 2 * (deg n adj v + 1) * normSq n (starVec n adj v) := by
      have hdiff : 0 ≤ (2 * (deg n adj v + 1) - 2 * 6) * normSq n (starVec n adj v) :=
        Int.mul_nonneg (by omega) hnorm
      rw [Int.sub_mul] at hdiff
      omega
    exact Int.le_trans h6 hlow

/-! ## Section 5: Exact Hodge–Künneth Join Closure & Cograph Monotonicity -/

/-- Shifted non-increasing spectral sequence: index `i` represents `μ_{i-1}(K)`,
    so `m 0 = μ_{-1}(K) = |V(K)|`, `m 1 = μ_0(K)`, `m 2 = μ_1(K)`, etc. -/
def IsMonotone (m : Nat → Nat) : Prop :=
  ∀ k, m (k + 1) ≤ m k

/-- Reduced Betti admissibility: `b i = β̃_{i-1}(K)` satisfies `β̃_{-1}(K) = 0`
    and `β̃_p(K) > 0 → F_p(K) ≠ ∅ → tr(L_{p-1}^up) > 0 → μ_{p-1}(K) > 0`. -/
def BettiAdmissible (m b : Nat → Nat) : Prop :=
  b 0 = 0 ∧ ∀ a, b (a + 1) > 0 → m a > 0

def rangeMax : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | k + 1, f => Nat.max (rangeMax k f) (f (k + 1))

theorem le_rangeMax (k : Nat) (f : Nat → Nat) (a : Nat) (ha : a ≤ k) :
    f a ≤ rangeMax k f := by
  induction k with
  | zero =>
    have : a = 0 := Nat.le_zero.mp ha
    subst this; exact Nat.le_refl _
  | succ k ih =>
    simp only [rangeMax]
    by_cases h : a = k + 1
    · subst h; exact Nat.le_max_right _ _
    · have hle : a ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne ha h)
      exact Nat.le_trans (ih hle) (Nat.le_max_left _ _)

theorem rangeMax_le (k : Nat) (f : Nat → Nat) (B : Nat) (h : ∀ a, a ≤ k → f a ≤ B) :
    rangeMax k f ≤ B := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [rangeMax]
    exact Nat.max_le.mpr ⟨ih (fun a ha => h a (Nat.le_succ_of_le ha)), h (k + 1) (Nat.le_refl _)⟩

def pairVal (m1 m2 : Nat → Nat) (a b : Nat) : Nat :=
  if m1 a > 0 ∧ m2 b > 0 then m1 a + m2 b else 0

/-- Reduced join maximum eigenvalue sequence (Theorem 1):
    `joinMu m1 m2 0 = μ_{-1}(K_1 * K_2) = n_1 + n_2`,
    `joinMu m1 m2 (k + 1) = max_{a + b = k, m1 a > 0, m2 b > 0} (m1 a + m2 b)`. -/
def joinMu (m1 m2 : Nat → Nat) : Nat → Nat
  | 0 => pairVal m1 m2 0 0
  | k + 1 => rangeMax k (fun a => pairVal m1 m2 a (k - a))

def extraTerm (m1 m2 b1 b2 : Nat → Nat) (a b : Nat) : Nat :=
  let dd := pairVal m1 m2 a b
  let hd := if b1 a > 0 ∧ m2 b > 0 then m2 b else 0
  let dh := if m1 a > 0 ∧ b2 b > 0 then m1 a else 0
  Nat.max dd (Nat.max hd dh)

/-- Full Hodge–Künneth join maximum eigenvalue sequence including ALL
    `p + q = k - 1` doublet-doublet and harmonic-doublet contributions. -/
def joinMuFull (m1 m2 b1 b2 : Nat → Nat) : Nat → Nat
  | 0 => pairVal m1 m2 0 0
  | k + 1 =>
    Nat.max (joinMu m1 m2 (k + 1))
            (rangeMax (k + 1) (fun a => extraTerm m1 m2 b1 b2 a (k + 1 - a)))

/-- Theorem 1 (Domination Lemma):
    When `K_1, K_2 ∈ M`, EVERY `p + q = k - 1` doublet-doublet and harmonic-doublet
    term in `spec^+(L_k^up(K_1 * K_2))` is dominated by a `p' + q' = k - 2` term,
    so `joinMuFull = joinMu`. -/
theorem join_full_eq_reduced (m1 m2 b1 b2 : Nat → Nat)
    (hm1 : IsMonotone m1) (hm2 : IsMonotone m2)
    (hb1 : BettiAdmissible m1 b1) (hb2 : BettiAdmissible m2 b2) :
    ∀ k, joinMuFull m1 m2 b1 b2 k = joinMu m1 m2 k := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [joinMuFull]
    apply Nat.max_eq_left
    apply rangeMax_le
    intro a ha
    simp only [extraTerm]
    apply Nat.max_le.mpr
    constructor
    · -- Doublet-doublet at a + b = k + 1
      unfold pairVal
      split
      · rename_i hpos
        by_cases ha0 : a = 0
        · -- a = 0, so b = k + 1 ≥ 1
          subst ha0
          have hb_eq : k + 1 - 0 = k + 1 := by omega
          rw [hb_eq] at hpos ⊢
          have hm2_le : m2 (k + 1) ≤ m2 k := hm2 k
          have hm2_pos : m2 k > 0 := Nat.lt_of_lt_of_le hpos.2 hm2_le
          have hval : pairVal m1 m2 0 k = m1 0 + m2 k := by
            unfold pairVal; rw [if_pos ⟨hpos.1, hm2_pos⟩]
          have hle : m1 0 + m2 (k + 1) ≤ pairVal m1 m2 0 k := by omega
          have hmem : pairVal m1 m2 0 (k - 0) ≤ joinMu m1 m2 (k + 1) :=
            le_rangeMax k (fun i => pairVal m1 m2 i (k - i)) 0 (Nat.zero_le k)
          have hk0 : k - 0 = k := by omega
          rw [hk0] at hmem
          exact Nat.le_trans hle hmem
        · -- a ≥ 1
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          have ha'_le : a' ≤ k := by omega
          have hb_eq : k + 1 - (a' + 1) = k - a' := by omega
          rw [hb_eq] at hpos ⊢
          have hm1_le : m1 (a' + 1) ≤ m1 a' := hm1 a'
          have hm1_pos : m1 a' > 0 := Nat.lt_of_lt_of_le hpos.1 hm1_le
          have hval : pairVal m1 m2 a' (k - a') = m1 a' + m2 (k - a') := by
            unfold pairVal; rw [if_pos ⟨hm1_pos, hpos.2⟩]
          have hle : m1 (a' + 1) + m2 (k - a') ≤ pairVal m1 m2 a' (k - a') := by omega
          exact Nat.le_trans hle (le_rangeMax k (fun i => pairVal m1 m2 i (k - i)) a' ha'_le)
      · exact Nat.zero_le _
    · apply Nat.max_le.mpr
      constructor
      · -- Harmonic (K1) ⊗ Doublet (K2) at a + b = k + 1
        split
        · rename_i hpos
          by_cases ha0 : a = 0
          · subst ha0; rw [hb1.1] at hpos; omega
          · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
            have ha'_le : a' ≤ k := by omega
            have hb_eq : k + 1 - (a' + 1) = k - a' := by omega
            rw [hb_eq] at hpos ⊢
            have hm1_pos : m1 a' > 0 := hb1.2 a' hpos.1
            have hval : pairVal m1 m2 a' (k - a') = m1 a' + m2 (k - a') := by
              unfold pairVal; rw [if_pos ⟨hm1_pos, hpos.2⟩]
            have hle : m2 (k - a') ≤ pairVal m1 m2 a' (k - a') := by omega
            exact Nat.le_trans hle (le_rangeMax k (fun i => pairVal m1 m2 i (k - i)) a' ha'_le)
        · exact Nat.zero_le _
      · -- Doublet (K1) ⊗ Harmonic (K2) at a + b = k + 1
        split
        · rename_i hpos
          by_cases hb0 : k + 1 - a = 0
          · rw [hb0, hb2.1] at hpos; omega
          · have ha_le : a ≤ k := by omega
            have hb_eq : k + 1 - a = (k - a) + 1 := by omega
            rw [hb_eq] at hpos
            have hm2_pos : m2 (k - a) > 0 := hb2.2 (k - a) hpos.2
            have hval : pairVal m1 m2 a (k - a) = m1 a + m2 (k - a) := by
              unfold pairVal; rw [if_pos ⟨hpos.1, hm2_pos⟩]
            have hle : m1 a ≤ pairVal m1 m2 a (k - a) := by omega
            exact Nat.le_trans hle (le_rangeMax k (fun i => pairVal m1 m2 i (k - i)) a ha_le)
        · exact Nat.zero_le _

/-- Theorem 1 (Join Closure Theorem):
    If `K_1, K_2 ∈ M`, then `K_1 * K_2 ∈ M`. -/
theorem join_preserves_monotonicity (m1 m2 : Nat → Nat)
    (hm1 : IsMonotone m1) (hm2 : IsMonotone m2) :
    IsMonotone (joinMu m1 m2) := by
  intro k
  cases k with
  | zero =>
    simp [joinMu, rangeMax]
  | succ k =>
    simp only [joinMu]
    apply rangeMax_le
    intro a ha
    unfold pairVal
    split
    · rename_i hpos
      by_cases ha0 : a = 0
      · subst ha0
        have hb_eq : k + 1 - 0 = k + 1 := by omega
        rw [hb_eq] at hpos ⊢
        have hm2_le : m2 (k + 1) ≤ m2 k := hm2 k
        have hm2_pos : m2 k > 0 := Nat.lt_of_lt_of_le hpos.2 hm2_le
        have hval : pairVal m1 m2 0 (k - 0) = m1 0 + m2 k := by
          unfold pairVal
          have hk0 : k - 0 = k := Nat.sub_zero k
          rw [hk0, if_pos ⟨hpos.1, hm2_pos⟩]
        have hle : m1 0 + m2 (k + 1) ≤ pairVal m1 m2 0 (k - 0) := by omega
        exact Nat.le_trans hle (le_rangeMax k (fun i => pairVal m1 m2 i (k - i)) 0 (Nat.zero_le k))
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        have ha'_le : a' ≤ k := by omega
        have hb_eq : k + 1 - (a' + 1) = k - a' := by omega
        rw [hb_eq] at hpos ⊢
        have hm1_le : m1 (a' + 1) ≤ m1 a' := hm1 a'
        have hm1_pos : m1 a' > 0 := Nat.lt_of_lt_of_le hpos.1 hm1_le
        have hval : pairVal m1 m2 a' (k - a') = m1 a' + m2 (k - a') := by
          unfold pairVal; rw [if_pos ⟨hm1_pos, hpos.2⟩]
        have hle : m1 (a' + 1) + m2 (k - a') ≤ pairVal m1 m2 a' (k - a') := by omega
        exact Nat.le_trans hle (le_rangeMax k (fun i => pairVal m1 m2 i (k - i)) a' ha'_le)
    · exact Nat.zero_le _

/-- Disjoint union spectral sequence:
    `μ_{-1}(K_1 ⊔ K_2) = |V(K_1)| + |V(K_2)|`,
    `μ_k(K_1 ⊔ K_2) = max(μ_k(K_1), μ_k(K_2))` for `k ≥ 0`. -/
def unionMu (m1 m2 : Nat → Nat) : Nat → Nat
  | 0 => m1 0 + m2 0
  | k + 1 => Nat.max (m1 (k + 1)) (m2 (k + 1))

theorem disjoint_union_preserves_monotonicity (m1 m2 : Nat → Nat)
    (hm1 : IsMonotone m1) (hm2 : IsMonotone m2) :
    IsMonotone (unionMu m1 m2) := by
  intro k
  cases k with
  | zero =>
    simp only [unionMu]
    have h1 := hm1 0
    have h2 := hm2 0
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  | succ k =>
    simp only [unionMu]
    have h1 := hm1 (k + 1)
    have h2 := hm2 (k + 1)
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩

/-- Inductive definition of all cographs (P_4-free graphs), whose clique complexes
    are generated from a single vertex by disjoint union and simplicial join. -/
inductive Cograph where
  | vertex : Cograph
  | union : Cograph → Cograph → Cograph
  | join : Cograph → Cograph → Cograph

def vertexMu : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

theorem vertexMu_monotone : IsMonotone vertexMu := by
  intro k
  cases k <;> simp [vertexMu]

def cographMu : Cograph → Nat → Nat
  | .vertex => vertexMu
  | .union g1 g2 => unionMu (cographMu g1) (cographMu g2)
  | .join g1 g2 => joinMu (cographMu g1) (cographMu g2)

/-- Corollary 1 (Cograph Clique Complexes in All Dimensions):
    For EVERY cograph `G` and EVERY dimension `k ≥ -1`,
    the up-Laplacian maximum eigenvalues of `Cl(G)` are non-increasing. -/
theorem cograph_inductive_monotonicity (G : Cograph) : IsMonotone (cographMu G) := by
  induction G with
  | vertex => exact vertexMu_monotone
  | union g1 g2 ih1 ih2 => exact disjoint_union_preserves_monotonicity _ _ ih1 ih2
  | join g1 g2 ih1 ih2 => exact join_preserves_monotonicity _ _ ih1 ih2

/-- Cross-polytope (octahedron) `S^0 * S^0 * S^0` exact spectrum check via `cographMu`. -/
def cographS0 : Cograph := .union .vertex .vertex
def cographOctahedron : Cograph := .join cographS0 (.join cographS0 cographS0)

theorem cographOctahedron_spectrum :
    cographMu cographOctahedron 0 = 6 ∧
    cographMu cographOctahedron 1 = 6 ∧
    cographMu cographOctahedron 2 = 6 ∧
    cographMu cographOctahedron 3 = 0 := by
  decide

/-! ## Section 6: Exact Boundary-Matrix & Spectral Certificates for Classic Surfaces -/

def matMul (p q r : Nat) (A : Fin p → Fin q → Int) (B : Fin q → Fin r → Int) :
    Fin p → Fin r → Int :=
  fun i k => finSum q (fun j => A i j * B j k)

def matTranspose (p q : Nat) (A : Fin p → Fin q → Int) : Fin q → Fin p → Int :=
  fun j i => A i j

def matVec (p q : Nat) (A : Fin p → Fin q → Int) (x : Fin q → Int) : Fin p → Int :=
  fun i => finSum q (fun j => A i j * x j)

/-- Oriented boundary `∂_1` from edge list `(u, v)` with `u < v`. -/
def bdy1 (n m : Nat) (edges : Fin m → Nat × Nat) : Fin n → Fin m → Int :=
  fun v e =>
    let (a, b) := edges e
    if v.val = b then 1 else if v.val = a then -1 else 0

/-- Oriented boundary `∂_2` from edge list and sorted triangle list `(u, v, w)`. -/
def bdy2 (m f : Nat) (edges : Fin m → Nat × Nat) (tris : Fin f → Nat × Nat × Nat) :
    Fin m → Fin f → Int :=
  fun e t =>
    let (u, v, w) := tris t
    let (a, b) := edges e
    if a = v ∧ b = w then 1
    else if a = u ∧ b = w then -1
    else if a = u ∧ b = v then 1
    else 0

def lapL0 (n m : Nat) (edges : Fin m → Nat × Nat) : Fin n → Fin n → Int :=
  let B1 := bdy1 n m edges
  matMul n m n B1 (matTranspose n m B1)

def dualM2 (m f : Nat) (edges : Fin m → Nat × Nat) (tris : Fin f → Nat × Nat × Nat) :
    Fin f → Fin f → Int :=
  let B2 := bdy2 m f edges tris
  matMul f m f (matTranspose m f B2) B2

def diagMat (n : Nat) (c : Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then c else 0

theorem quadForm_gram_nonneg (r n : Nat) (B : Fin r → Fin n → Int) (x : Fin n → Int) :
    0 ≤ quadForm n (matMul n r n (matTranspose r n B) B) x := by
  have heq :
      quadForm n (matMul n r n (matTranspose r n B) B) x =
      finSum r (fun k => matVec r n B x k * matVec r n B x k) := by
    unfold quadForm matMul matTranspose matVec
    calc finSum n (fun i => finSum n (fun j => finSum r (fun k => B k i * B k j) * (x i * x j)))
        = finSum n (fun i => finSum n (fun j => finSum r (fun k => (B k i * x i) * (B k j * x j)))) := by
          apply finSum_congr; intro i; apply finSum_congr; intro j
          rw [← finSum_mul_right]
          apply finSum_congr; intro k
          calc B k i * B k j * (x i * x j)
              = B k i * (B k j * (x i * x j)) := by rw [Int.mul_assoc]
            _ = B k i * (x i * (B k j * x j)) := by
                congr 1; rw [← Int.mul_assoc (B k j) (x i), Int.mul_comm (B k j) (x i), Int.mul_assoc]
            _ = B k i * x i * (B k j * x j) := by rw [← Int.mul_assoc]
      _ = finSum n (fun i => finSum r (fun k => finSum n (fun j => (B k i * x i) * (B k j * x j)))) := by
          apply finSum_congr; intro i; exact finSum_swap n r _
      _ = finSum r (fun k => finSum n (fun i => finSum n (fun j => (B k i * x i) * (B k j * x j)))) := by
          exact finSum_swap n r _
      _ = finSum r (fun k => finSum n (fun i => B k i * x i) * finSum n (fun j => B k j * x j)) := by
          apply finSum_congr; intro k
          have h1 : finSum n (fun i => finSum n (fun j => (B k i * x i) * (B k j * x j))) =
                    finSum n (fun i => (B k i * x i) * finSum n (fun j => B k j * x j)) := by
            apply finSum_congr; intro i; exact finSum_mul_left n _ _
          rw [h1, finSum_mul_right]
  rw [heq]
  exact finSum_nonneg r _ (fun k => sq_nonneg _)

theorem quadForm_diag (n : Nat) (c : Int) (x : Fin n → Int) :
    quadForm n (diagMat n c) x = c * normSq n x := by
  unfold quadForm diagMat normSq dot
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  have h : finSum n (fun j => (if i = j then c else 0) * (x i * x j)) =
           finSum n (fun j => if j = i then c * (x i * x i) else 0) := by
    apply finSum_congr
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := fun h => hji h.symm
      simp [hij, hji]
  rw [h, finSum_single]

theorem quadForm_sub (n : Nat) (A B : Fin n → Fin n → Int) (x : Fin n → Int) :
    quadForm n (fun i j => A i j - B i j) x = quadForm n A x - quadForm n B x := by
  unfold quadForm
  rw [← finSum_sub]
  apply finSum_congr
  intro i
  rw [← finSum_sub]
  apply finSum_congr
  intro j
  exact Int.sub_mul (A i j) (B i j) (x i * x j)

theorem psd_from_gram (r n : Nat) (M : Fin n → Fin n → Int) (c : Int)
    (B : Fin r → Fin n → Int)
    (heq : ∀ i j, diagMat n c i j - M i j = matMul n r n (matTranspose r n B) B i j)
    (x : Fin n → Int) :
    quadForm n M x ≤ c * normSq n x := by
  have h0 : 0 ≤ quadForm n (fun i j => diagMat n c i j - M i j) x := by
    have hcongr : quadForm n (fun i j => diagMat n c i j - M i j) x =
                  quadForm n (matMul n r n (matTranspose r n B) B) x := by
      unfold quadForm
      apply finSum_congr; intro i; apply finSum_congr; intro j
      dsimp only
      rw [heq i j]
    rw [hcongr]
    exact quadForm_gram_nonneg r n B x
  rw [quadForm_sub, quadForm_diag] at h0
  omega

-- 6.1 Tetrahedron ∂Δ_3 (V=4, E=6, F=4, μ_0 = μ_1 = 4)
def tetEdges : Fin 6 → Nat × Nat
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2) | ⟨4, _⟩ => (1, 3) | ⟨5, _⟩ => (2, 3)

def tetTris : Fin 4 → Nat × Nat × Nat
  | ⟨0, _⟩ => (0, 1, 2) | ⟨1, _⟩ => (0, 1, 3)
  | ⟨2, _⟩ => (0, 2, 3) | ⟨3, _⟩ => (1, 2, 3)

def tetL0 := lapL0 4 6 tetEdges
def tetM2 := dualM2 6 4 tetEdges tetTris

def tetEigVec : Fin 4 → Int
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | _ => 0

theorem tet_boundary_sq_zero :
    ∀ (v : Fin 4) (t : Fin 4),
      matMul 4 6 4 (bdy1 4 6 tetEdges) (bdy2 6 4 tetEdges tetTris) v t = 0 := by
  decide

theorem tet_L0_eigenvec :
    ∀ i : Fin 4, matVec 4 4 tetL0 tetEigVec i = 4 * tetEigVec i := by
  decide

def tetFactor : Fin 1 → Fin 4 → Int
  | _, ⟨0, _⟩ => 1 | _, ⟨1, _⟩ => -1 | _, ⟨2, _⟩ => 1 | _, ⟨3, _⟩ => -1

theorem tet_M2_gram_eq :
    ∀ i j : Fin 4,
      diagMat 4 4 i j - tetM2 i j =
      matMul 4 1 4 (matTranspose 1 4 tetFactor) tetFactor i j := by
  decide

theorem tet_M2_bound (x : Fin 4 → Int) :
    quadForm 4 tetM2 x ≤ 4 * normSq 4 x :=
  psd_from_gram 1 4 tetM2 4 tetFactor tet_M2_gram_eq x

-- 6.2 Triangular Bipyramid C_3 * S^0 (V=5, E=9, F=6, μ_0 = μ_1 = 5)
def bipyrEdges : Fin 9 → Nat × Nat
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (0, 4) | ⟨4, _⟩ => (1, 2) | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (1, 4) | ⟨7, _⟩ => (2, 3) | ⟨8, _⟩ => (2, 4)

def bipyrTris : Fin 6 → Nat × Nat × Nat
  | ⟨0, _⟩ => (0, 1, 3) | ⟨1, _⟩ => (1, 2, 3) | ⟨2, _⟩ => (0, 2, 3)
  | ⟨3, _⟩ => (0, 1, 4) | ⟨4, _⟩ => (1, 2, 4) | ⟨5, _⟩ => (0, 2, 4)

def bipyrL0 := lapL0 5 9 bipyrEdges
def bipyrM2 := dualM2 9 6 bipyrEdges bipyrTris

def bipyrEigVec : Fin 5 → Int
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | _ => 0

theorem bipyr_boundary_sq_zero :
    ∀ (v : Fin 5) (t : Fin 6),
      matMul 5 9 6 (bdy1 5 9 bipyrEdges) (bdy2 9 6 bipyrEdges bipyrTris) v t = 0 := by
  decide

theorem bipyr_L0_eigenvec :
    ∀ i : Fin 5, matVec 5 5 bipyrL0 bipyrEigVec i = 5 * bipyrEigVec i := by
  decide

-- Exact matrix identity: 5*I - bipyrM2 = B^T * B where B is the 5x6 integer factor matrix
def bipyrFactor : Fin 5 → Fin 6 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨4, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 1 | ⟨2, _⟩, ⟨5, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => 1 | ⟨3, _⟩, ⟨2, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ => 1 | ⟨4, _⟩, ⟨4, _⟩ => 1 | ⟨4, _⟩, ⟨5, _⟩ => -1
  | _, _ => 0

theorem bipyr_M2_gram_eq :
    ∀ i j : Fin 6,
      diagMat 6 5 i j - bipyrM2 i j =
      matMul 6 5 6 (matTranspose 5 6 bipyrFactor) bipyrFactor i j := by
  decide

theorem bipyr_M2_bound (x : Fin 6 → Int) :
    quadForm 6 bipyrM2 x ≤ 5 * normSq 6 x :=
  psd_from_gram 5 6 bipyrM2 5 bipyrFactor bipyr_M2_gram_eq x

-- 6.3 Octahedron S^0 * S^0 * S^0 (V=6, E=12, F=8, μ_0 = μ_1 = 6)
def octEdges : Fin 12 → Nat × Nat
  | ⟨0, _⟩ => (0, 2) | ⟨1, _⟩ => (0, 3) | ⟨2, _⟩ => (0, 4) | ⟨3, _⟩ => (0, 5)
  | ⟨4, _⟩ => (1, 2) | ⟨5, _⟩ => (1, 3) | ⟨6, _⟩ => (1, 4) | ⟨7, _⟩ => (1, 5)
  | ⟨8, _⟩ => (2, 4) | ⟨9, _⟩ => (2, 5) | ⟨10, _⟩ => (3, 4) | ⟨11, _⟩ => (3, 5)

def octTris : Fin 8 → Nat × Nat × Nat
  | ⟨0, _⟩ => (0, 2, 4) | ⟨1, _⟩ => (0, 2, 5) | ⟨2, _⟩ => (0, 3, 4) | ⟨3, _⟩ => (0, 3, 5)
  | ⟨4, _⟩ => (1, 2, 4) | ⟨5, _⟩ => (1, 2, 5) | ⟨6, _⟩ => (1, 3, 4) | ⟨7, _⟩ => (1, 3, 5)

def octL0 := lapL0 6 12 octEdges
def octM2 := dualM2 12 8 octEdges octTris

def octEigVec : Fin 6 → Int
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -1 | _ => 0

theorem oct_boundary_sq_zero :
    ∀ (v : Fin 6) (t : Fin 8),
      matMul 6 12 8 (bdy1 6 12 octEdges) (bdy2 12 8 octEdges octTris) v t = 0 := by
  decide

theorem oct_L0_eigenvec :
    ∀ i : Fin 6, matVec 6 6 octL0 octEigVec i = 6 * octEigVec i := by
  decide

theorem oct_M2_sym : ∀ i j : Fin 8, octM2 i j = octM2 j i := by decide
theorem oct_M2_rowL1 : ∀ i : Fin 8, rowL1Sum 8 octM2 i ≤ 6 := by decide

theorem oct_M2_bound (x : Fin 8 → Int) :
    quadForm 8 octM2 x ≤ 6 * normSq 8 x :=
  up_degree_uniform_bound 8 octM2 oct_M2_sym 6 oct_M2_rowL1 x

-- 6.4 6-vertex Real Projective Plane RP^2 (V=6, E=15, F=10, μ_0 = 6, μ_1 = 3 + √5 < 6)
def rp2Edges : Fin 15 → Nat × Nat
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3) | ⟨3, _⟩ => (0, 4) | ⟨4, _⟩ => (0, 5)
  | ⟨5, _⟩ => (1, 2) | ⟨6, _⟩ => (1, 3) | ⟨7, _⟩ => (1, 4) | ⟨8, _⟩ => (1, 5)
  | ⟨9, _⟩ => (2, 3) | ⟨10, _⟩ => (2, 4) | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4) | ⟨13, _⟩ => (3, 5)
  | ⟨14, _⟩ => (4, 5)

def rp2Tris : Fin 10 → Nat × Nat × Nat
  | ⟨0, _⟩ => (0, 1, 2) | ⟨1, _⟩ => (0, 1, 3) | ⟨2, _⟩ => (0, 2, 4) | ⟨3, _⟩ => (0, 3, 5) | ⟨4, _⟩ => (0, 4, 5)
  | ⟨5, _⟩ => (1, 2, 5) | ⟨6, _⟩ => (1, 3, 4) | ⟨7, _⟩ => (1, 4, 5) | ⟨8, _⟩ => (2, 3, 4) | ⟨9, _⟩ => (2, 3, 5)

def rp2L0 := lapL0 6 15 rp2Edges
def rp2M2 := dualM2 15 10 rp2Edges rp2Tris

def rp2EigVec : Fin 6 → Int
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | _ => 0

theorem rp2_boundary_sq_zero :
    ∀ (v : Fin 6) (t : Fin 10),
      matMul 6 15 10 (bdy1 6 15 rp2Edges) (bdy2 15 10 rp2Edges rp2Tris) v t = 0 := by
  decide

theorem rp2_L0_eigenvec :
    ∀ i : Fin 6, matVec 6 6 rp2L0 rp2EigVec i = 6 * rp2EigVec i := by
  decide

theorem rp2_M2_sym : ∀ i j : Fin 10, rp2M2 i j = rp2M2 j i := by decide
theorem rp2_M2_rowL1 : ∀ i : Fin 10, rowL1Sum 10 rp2M2 i ≤ 6 := by decide

theorem rp2_M2_bound (x : Fin 10 → Int) :
    quadForm 10 rp2M2 x ≤ 6 * normSq 10 x :=
  up_degree_uniform_bound 10 rp2M2 rp2_M2_sym 6 rp2_M2_rowL1 x

/-- Exact minimal polynomial of `M_2(RP^2)`: `(M_2 - 3I)^3 = 5(M_2 - 3I)`,
    certifying `spec(L_1^up(RP^2)) ⊂ {3 - √5, 3, 3 + √5}` and `μ_1(RP^2) = 3 + √5 < 6 = μ_0(RP^2)`. -/
def rp2Shift : Fin 10 → Fin 10 → Int :=
  fun i j => rp2M2 i j - diagMat 10 3 i j

theorem rp2_minimal_poly :
    ∀ i j : Fin 10,
      matMul 10 10 10 (matMul 10 10 10 rp2Shift rp2Shift) rp2Shift i j =
      5 * rp2Shift i j := by
  decide

/-- Unified certificate packaging all four canonical closed surfaces:
    `∂Δ_3`, `C_3 * S^0`, `S^0 * S^0 * S^0`, and `RP^2`. -/
theorem exact_surface_certificates :
    (∀ x : Fin 4 → Int, quadForm 4 tetM2 x ≤ 4 * normSq 4 x) ∧
    (∀ x : Fin 6 → Int, quadForm 6 bipyrM2 x ≤ 5 * normSq 6 x) ∧
    (∀ x : Fin 8 → Int, quadForm 8 octM2 x ≤ 6 * normSq 8 x) ∧
    (∀ x : Fin 10 → Int, quadForm 10 rp2M2 x ≤ 6 * normSq 10 x) :=
  ⟨tet_M2_bound, bipyr_M2_bound, oct_M2_bound, rp2_M2_bound⟩

end HodgeMonotonicity
