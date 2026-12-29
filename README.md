# Monotonicity of Extremal Combinatorial Hodge Up-Laplacian Eigenvalues

This repository contains the manuscript (`paper.tex` / `paper.pdf`) and a **26-theorem standalone zero-dependency Lean 4.16.0 formalization** (`lean/`) establishing exact structural spectral identities, universal sharp combinatorial upper bounds, and elementary surface/cograph proofs for the combinatorial Hodge up-Laplacian extremal eigenvalues $\mu_k(K) = \lambda_{\max}(L_k^{\mathrm{up}}(K)) = \sigma_{\max}(\partial_{k+1})^2$ studied by Chen, O, and Wang (`arXiv:2606.19742`, 2026).

## Relation to Independent Work

An independent full resolution of Chen–O–Wang's Conjecture 1.1 ($\sigma_{\max}(\partial_{k+1}) \le \sigma_{\max}(\partial_k)$ for all finite simplicial complexes) in Lean 4 has appeared in **`lefttosolve2/open-math-agents`** (`proofs/arxiv-2606.19742.lean`, 2026) via `localization_bound`. Our paper provides complementary, non-overlapping structural contributions:
- **Exact Hodge–Künneth Up-Laplacian Multiset Spectrum Formula** for arbitrary simplicial joins $K_1 * K_2$ incorporating arbitrary reduced Betti numbers $\tilde{\beta}_r$ (Theorem 3.2), plus the explicit join-closure theorem and exact cograph/cross-polytope formulas;
- **Universal $k$-Dimensional Simplex Up-Degree Sum Bound** $\mu_k(K) \le \max_{\tau \in F_{k+1}} \sum_{\sigma \subset \tau} \deg^{\mathrm{up}}(\sigma)$ (Theorem 4.1), generalizing Anderson–Morley to all dimensions and sharp on triangle books, Steiner triple systems, and linear $3$-uniform hypergraphs;
- **Elementary surface proofs and exact algebraic surface certificates** ($\mathbb{R}P^2$ minimal polynomial $(M_2-3I)^3 = 5(M_2-3I)$, $7$-vertex Möbius torus quartic) together with a **26-theorem zero-dependency Lean 4.16.0 library**.

## Main Results

1. **Theorem 1 (Exact Hodge–Künneth Join Spectrum & Closure of $\mathcal{M}$):**
   - Exact multiset formula for $\operatorname{spec}^+(L_k^{\mathrm{up}}(K_1 * K_2))$ for all $k \ge -1$ in terms of the positive up-Laplacian spectra and reduced Betti numbers of $K_1$ and $K_2$.
   - Domination & Closure Theorem: the monotonicity class $\mathcal{M}$ is closed under both **disjoint union** $\sqcup$ and **simplicial join** $*$.
   - **Corollary:** Conjecture holds in **all dimensions $k \ge 0$** for every **cograph clique complex** $\operatorname{Cl}(G)$ ($P_4$-free graphs, including all complete multipartite flag complexes, Turán graphs, threshold graphs, and cross-polytopes $\partial\beta_d = (S^0)^{*d}$), as well as all cones, suspensions, and iterated joins/unions of shifted complexes, graphs, and closed triangulated $2$-manifolds.
2. **Theorem 2 (Universal $k$-Dimensional Simplex Up-Degree Sum Bound):**
   - $\mu_k(K) \le \max_{\tau \in F_{k+1}(K)} \sum_{\sigma \subset \tau,\, |\sigma|=k+1} \deg^{\mathrm{up}}(\sigma)$ for every simplicial complex $K$ and every $k \ge 0$.
   - Exact sharpness on graphs ($k=0$, Anderson–Morley bound), triangle books $B_m = K_2 * \overline{K_m}$ ($\mu_1 = m + 2$), and Steiner triple systems / linear $3$-uniform hypergraphs ($\mu_1 = 3 \le \mu_0$).
3. **Theorem 3 (Complete Resolution for All Closed Triangulated $2$-Manifolds):**
   - Resolves Chen–O–Wang's conjecture for every bounded-up-degree $2$-complex ($\max_\tau \sum_{e \subset \tau} \deg^{\mathrm{up}}(e) \le \Delta(K^{(1)}) + 1$), **every closed triangulated $2$-manifold** (orientable or non-orientable, of arbitrary genus, via Euler's identity $6\chi = \sum_v (6 - \deg(v))$), and bordered surfaces with $\Delta \ge 5$, $\Delta \le 3$, or no interior-only triangles.
4. **Theorem 4 (Flag-Complex Extremality & Exact Certificates):**
   - Rank-one Loewner monotonicity under simplex addition reduces the $k$-th extremal check on a fixed $k$-skeleton to maximal $(k+1)$-fillings ($\operatorname{Cl}(G)$ at $k = 1$).
   - Exact boundary-matrix and minimal-polynomial certificates for $\partial\Delta_3$, $C_3 * S^0$, octahedron $(S^0)^{*3}$, $6$-vertex $\mathbb{R}P^2$ ($(M_2 - 3I)^3 = 5(M_2 - 3I)$), $7$-vertex Möbius torus, and $12$-vertex icosahedron.

## Lean 4.16.0 Formalization Table

All theorems in [`lean/HodgeMonotonicity.lean`](lean/HodgeMonotonicity.lean) are audited by [`lean/HodgeMonotonicity/Audit.lean`](lean/HodgeMonotonicity/Audit.lean) with **0 `sorry`**, **0 `Classical.choice`**, and **0 custom axioms**.

| Paper Result | Lean 4 Theorem | Axioms |
|---|---|---|
| Theorem 4 (Rank-1 PSD monotonicity) | `flag_extremality_psd`, `iterated_rankOne_psd` | `propext, Quot.sound` |
| Theorem 2 (Gershgorin quadratic form) | `up_degree_gershgorin_bound`, `up_degree_uniform_bound` | `propext, Quot.sound` |
| Lemma 5.1 ($\mu_0(G) \ge \Delta(G)+1$) | `max_degree_lower_bound` | `propext, Quot.sound` |
| Theorem 3 (Euler classification) | `closed_surface_euler_classification` | `propext, Quot.sound` |
| Theorem 3 ($\Delta \ge 5$ surfaces) | `surface_delta_ge_5_monotonicity` | `propext, Quot.sound` |
| Theorem 1 (Domination lemma) | `join_full_eq_reduced` | `propext, Quot.sound` |
| Theorem 1 (Join closure) | `join_preserves_monotonicity` | `propext, Quot.sound` |
| Theorem 1 (Disjoint union closure) | `disjoint_union_preserves_monotonicity` | `propext, Quot.sound` |
| Corollary 3.3 (All cographs) | `cograph_inductive_monotonicity` | `propext, Quot.sound` |
| Corollary 3.3 (Octahedron $\partial\beta_3$) | `cographOctahedron_spectrum` | *(none)* |
| Table 1 ($\partial\Delta_3, C_3*S^0, \partial\beta_3, \mathbb{R}P^2$) | `tet_boundary_sq_zero`, `tet_L0_eigenvec`, `tet_M2_bound`, `bipyr_boundary_sq_zero`, `bipyr_L0_eigenvec`, `bipyr_M2_bound`, `oct_boundary_sq_zero`, `oct_L0_eigenvec`, `oct_M2_bound`, `rp2_boundary_sq_zero`, `rp2_L0_eigenvec`, `rp2_M2_bound`, `rp2_minimal_poly`, `exact_surface_certificates` | `propext, Quot.sound` |

## Build Instructions

### Lean 4.16.0
```powershell
cd lean
lake build
lake build HodgeMonotonicity.Audit
```

### LaTeX Paper
```powershell
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
