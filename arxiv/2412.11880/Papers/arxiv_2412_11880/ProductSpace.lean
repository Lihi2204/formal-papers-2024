module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v2 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11880.ChambollePock
public import Papers.arxiv_2412_11880.NormalCone

/-!
# Multi-Operator Inclusions via the Product Hilbert Space

Formalization of Section 10 of `arXiv:2412.11880v2` (`arxivFinal.tex`, October 28, 2025): lifting
multi-operator monotone inclusions $0 \in A x + \sum_{j \in \iota} L_j^* B_j L_j x$ over a finite
family of real Hilbert spaces $(Y_j)_{j \in \iota}$ into the two-operator
Eckstein–Ferris–Pennanen–Robinson (EFPR) duality framework on the $L^2$ product Hilbert space
$Y = \bigoplus_{j \in \iota}^{\ell^2} Y_j$ (`PiLp 2 Y`), with stacked continuous linear operator
$L : x \mapsto (L_j x)_{j \in \iota}$ (`piLpCLM L`) and coordinatewise product operator
$B = \prod_{j \in \iota} B_j$ (`piLpOp B`).

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Product-space continuous linear operator and coordinatewise set-valued operator**:
  `piLpCLM`, `piLpCLM_def`, `piLpCLM_apply`, `ofLp_piLpCLM_apply`, `adjoint_piLpCLM_apply`,
  `piLpOp`, `piLpOp_def`, `mem_piLpOp_iff`, `opInv_piLpOp`, `isSetMonotone_piLpOp`,
  `isMaximalMonotone_piLpOp`, `isParamonotone_piLpOp`, `resolvent_piLpOp`, `resolvent_piLpOp_eq`.
- **Primal multi-operator inclusion equivalence**:
  `image_adjoint_piLpCLM_piLpOp`, `primalOp_piLp`, `mem_primalSol_piLp_iff`,
  `mem_primalSol_piLp_iff_exists`.
- **Dual inclusion, paramonotone primal recovery, and multi-valued inverse counterexample**:
  `mem_dualSol_piLp_iff_forall_mem`, `mem_dualSol_piLp_iff`,
  `forall_zero_mem_sub_image_of_mem_dualSol_piLp`,
  `mem_dualSol_piLp_iff_of_isAtMostSingleValued`, `preimage_piLpCLM_opInv_piLpOp_inter_eq`,
  `primalSol_piLp_eq_iInter_of_mem_dualSol`,
  `primalSol_piLp_eq_iInter_of_isAtMostSingleValued`,
  `dualSol_piLp_coord_system_counterexample`.
- **Multi-set split convex feasibility via normal cones**:
  `piLpSet`, `piLpSet_def`, `mem_piLpSet_iff`, `preimage_piLpCLM_piLpSet`, `interior_piLpSet`,
  `convexNormalCone_piLpSet`, `polarCone_piLpSet_of_cone`, `primalSol_piLp_convexNormalCone`,
  `dualSol_piLp_convexNormalCone`, `dualSol_piLp_convexNormalCone_eq_closure`,
  `dualSol_piLp_convexNormalCone_of_cone`, `dualSol_piLp_convexNormalCone_properCone`,
  `dualSol_piLp_convexNormalCone_submodule`,
  `dualSol_piLp_convexNormalCone_eq_singleton_zero`.
- **Product-space Chambolle–Pock operator and fixed-point characterization**:
  `chambollePockOp_piLp_fst`, `chambollePockOp_piLp_snd`, `chambollePockOp_piLp_snd_apply`,
  `chambollePockOp_piLp_apply`, `mem_fixedPoints_chambollePockOp_piLp_iff`,
  `fixedPoints_chambollePockOp_piLp_of_isParamonotone`.

## Source correspondence

Formalizes Section 10 (`\label{s:prod}`, lines 2277–2405) of `arXiv:2412.11880v2`
(`arxivFinal.tex`, October 28, 2025), indexing factors over an arbitrary finite index type `ι`
(normalizing routine index slips in the text such as $m$ vs. $n$ and $L_j^{-1}(V_j)$) and stating
algebraic/conic identities in `\label{c:feasprod}` at their natural generality:
- Product Hilbert space setup (lines 2283–2312) and `\label{e:P}`: `piLpCLM`,
  `adjoint_piLpCLM_apply`, `piLpOp`, `opInv_piLpOp`, `isSetMonotone_piLpOp`,
  `isMaximalMonotone_piLpOp`, `resolvent_piLpOp`, `resolvent_piLpOp_eq`,
  `image_adjoint_piLpCLM_piLpOp`, `primalOp_piLp`, `mem_primalSol_piLp_iff`,
  `mem_primalSol_piLp_iff_exists`.
- Dual problem `\label{e:D}` and Proposition 10.1 (lines 2316–2340):
  `isParamonotone_piLpOp`, `mem_dualSol_piLp_iff_forall_mem`, `mem_dualSol_piLp_iff`,
  `forall_zero_mem_sub_image_of_mem_dualSol_piLp`,
  `mem_dualSol_piLp_iff_of_isAtMostSingleValued`, `preimage_piLpCLM_opInv_piLpOp_inter_eq`,
  `primalSol_piLp_eq_iInter_of_mem_dualSol`,
  `primalSol_piLp_eq_iInter_of_isAtMostSingleValued`,
  `dualSol_piLp_coord_system_counterexample`.
- Corollary 10.2 (`\label{c:feasprod}`, lines 2344–2375):
  - Product set and normal cone setup: `piLpSet`, `convexNormalCone_piLpSet`,
    `polarCone_piLpSet_of_cone`, `interior_piLpSet`.
  - `\label{c:feasprod1}`: `primalSol_piLp_convexNormalCone`.
  - `\label{c:feasprod2}`: `dualSol_piLp_convexNormalCone`,
    `dualSol_piLp_convexNormalCone_eq_closure`.
  - `\label{c:feasprod3}`: `dualSol_piLp_convexNormalCone_of_cone`,
    `dualSol_piLp_convexNormalCone_properCone`.
  - `\label{c:feasprod4}`: `dualSol_piLp_convexNormalCone_submodule`.
  - `\label{c:feasprod5}`: `dualSol_piLp_convexNormalCone_eq_singleton_zero`.
- Product-space Chambolle–Pock iteration (`\label{e:Tprod}`, lines 2379–2400):
  `chambollePockOp_piLp_fst`, `chambollePockOp_piLp_snd`, `chambollePockOp_piLp_snd_apply`,
  `chambollePockOp_piLp_apply`, `mem_fixedPoints_chambollePockOp_piLp_iff`,
  `fixedPoints_chambollePockOp_piLp_of_isParamonotone`.

## Formalization Notes

- **Shared primal witness vs. coordinatewise image in `\label{e:D}` and Proposition 10.1
  (`arxivFinal.tex`, lines 2320–2336)**:
  For the product triple $(A, L, B)$ with $Y = \prod_{j=1}^n Y_j$, $L x = (L_j x)_{j=1}^n$, and
  $B = \prod_{j=1}^n B_j$, the dual inclusion $0 \in B^{-1} y - L A^{-1}(-L^* y)$ requires a
  single vector $x \in A^{-1}\bigl(-\sum_{j=1}^n L_j^* y_j\bigr)$ satisfying
  $0 \in B_i^{-1}(y_i) - \{L_i x\}$ simultaneously for all $i$. Writing this coordinatewise as
  $(\forall i)\; 0 \in B_i^{-1}(y_i) - L_i A^{-1}\bigl(-\sum_{j=1}^n L_j^* y_j\bigr)$ in
  `\label{e:D}` exchanges $\exists x \in A^{-1}(-L^* y),\; \forall i$ with
  $\forall i,\; \exists x_i \in A^{-1}(-L^* y)$ when $A^{-1}(-L^* y)$ is multi-valued:
  - `mem_dualSol_piLp_iff` characterizes genuine dual solutions $y \in K = \mathrm{sol}(A, L, B)^*$
    via a shared witness $x \in A^{-1}\bigl(-\sum_{j \in \iota} L_j^* y_j\bigr)$,
    `forall_zero_mem_sub_image_of_mem_dualSol_piLp` proves the forward implication to
    `\label{e:D}`, and `mem_dualSol_piLp_iff_of_isAtMostSingleValued` proves exact equivalence
    when $\iota$ is nonempty and $A^{-1}$ is at most single-valued.
  - `primalSol_piLp_eq_iInter_of_mem_dualSol` proves Proposition 10.1 for every genuine dual
    solution $y \in K$ (with `primalSol_piLp_eq_iInter_of_isAtMostSingleValued` covering solutions
    of `\label{e:D}` when $A^{-1}$ is at most single-valued).
  - `dualSol_piLp_coord_system_counterexample` exhibits $X = \mathbb{R}$,
    $Y_1 = Y_2 = \mathbb{R}$, $L_1 = L_2 = \mathrm{Id}_{\mathbb{R}}$, $A = 0$,
    $B_1 = B_2 = \mathrm{Id}_{\mathbb{R}}$, and $y = (1, -1)$, satisfying all standing maximal
    monotonicity and paramonotonicity assumptions with $Z = \{0\}$, such that $y$ satisfies
    `\label{e:D}` coordinatewise ($x_1 = 1$ and $x_2 = -1$ in $A^{-1}(0) = \mathbb{R}$) while
    $y \notin K$ and $\bigcap_{i=1}^2 L_i^{-1} B_i^{-1}(y_i) \cap A^{-1}(-L^* y) = \varnothing
    \neq Z$.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open MonotoneOperator Set Submodule VariationalAnalysis
open scoped InnerProductSpace Pointwise

/-! ### Product-Space Continuous Linear Map and Set-Valued Operator Infrastructure -/

section PiLpCLM

variable {ι : Type*} {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  {Y : ι → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)] [∀ j, TopologicalSpace (Y j)]

/-- Stacked continuous linear operator $x \mapsto (L_j x)_{j \in \iota}$ from $X$ into the $L^2$
product space `PiLp 2 Y`. -/
def piLpCLM (L : ∀ j : ι, X →L[ℝ] Y j) : X →L[ℝ] PiLp 2 Y where
  toFun x := WithLp.toLp 2 (fun j ↦ L j x)
  map_add' x₁ x₂ := by
    ext j
    exact map_add (L j) x₁ x₂
  map_smul' c x := by
    ext j
    exact map_smul (L j) c x
  cont := (PiLp.continuous_toLp 2 Y).comp (continuous_pi fun j ↦ (L j).continuous)

theorem piLpCLM_def (L : ∀ j : ι, X →L[ℝ] Y j) :
    (piLpCLM L : X → PiLp 2 Y) = fun x ↦ WithLp.toLp 2 (fun j ↦ L j x) := rfl

/-- Evaluation of `piLpCLM L` at $x \in X$ as an `L^2` tuple. -/
theorem piLpCLM_apply (L : ∀ j : ι, X →L[ℝ] Y j) (x : X) :
    piLpCLM L x = WithLp.toLp 2 (fun j ↦ L j x) := rfl

@[simp, grind =]
theorem ofLp_piLpCLM_apply (L : ∀ j : ι, X →L[ℝ] Y j) (x : X) (j : ι) :
    (piLpCLM L x).ofLp j = L j x := rfl

end PiLpCLM

section AdjointPiLpCLM

variable {ι : Type*} [Fintype ι]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]

/-- The Hilbert-space adjoint of `piLpCLM L` maps $y = (y_j)_{j \in \iota} \in \mathrm{PiLp}\,2\,Y$
to $\sum_{j \in \iota} L_j^* y_j$. -/
@[simp, grind =]
theorem adjoint_piLpCLM_apply (L : ∀ j : ι, X →L[ℝ] Y j) (y : PiLp 2 Y) :
    (piLpCLM L).adjoint y = ∑ j : ι, (L j).adjoint (y.ofLp j) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofLp_piLpCLM_apply, ← ContinuousLinearMap.adjoint_inner_right]

end AdjointPiLpCLM

section PiLpOpBasic

variable {ι : Type*} {Y : ι → Type*}

/-- Coordinatewise set-valued product operator $\prod_{j \in \iota} B_j$ on `PiLp 2 Y`, mapping
$y = (y_j)_{j \in \iota}$ to $\{w \mid \forall j,\; w_j \in B_j(y_j)\}$. -/
def piLpOp (B : ∀ j : ι, Y j → Set (Y j)) (y : PiLp 2 Y) : Set (PiLp 2 Y) :=
  {w | ∀ j : ι, w.ofLp j ∈ B j (y.ofLp j)}

theorem piLpOp_def (B : ∀ j : ι, Y j → Set (Y j)) (y : PiLp 2 Y) :
    piLpOp B y = {w | ∀ j : ι, w.ofLp j ∈ B j (y.ofLp j)} := rfl

@[simp, grind =]
theorem mem_piLpOp_iff {B : ∀ j : ι, Y j → Set (Y j)} {y w : PiLp 2 Y} :
    w ∈ piLpOp B y ↔ ∀ j : ι, w.ofLp j ∈ B j (y.ofLp j) := Iff.rfl

/-- Relational inversion commutes with `piLpOp`:
$\bigl(\prod_{j \in \iota} B_j\bigr)^{-1} = \prod_{j \in \iota} B_j^{-1}$. -/
@[simp, grind =]
theorem opInv_piLpOp (B : ∀ j : ι, Y j → Set (Y j)) :
    opInv (piLpOp B) = piLpOp (fun j ↦ opInv (B j)) := rfl

end PiLpOpBasic

section PiLpOpMonotone

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]

/-- A finite $L^2$-product `piLpOp B` of monotone operators on heterogeneous real inner product
spaces $(Y_j)_{j \in \iota}$ is monotone. -/
theorem isSetMonotone_piLpOp {B : ∀ j : ι, Y j → Set (Y j)} (hB : ∀ j : ι, IsSetMonotone (B j)) :
    IsSetMonotone (piLpOp B) := by
  rw [isSetMonotone_iff]
  intro y₁ y₂ w₁ w₂ hw₁ hw₂
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun j _ ↦
    (isSetMonotone_iff.mp (hB j)) (mem_piLpOp_iff.mp hw₁ j) (mem_piLpOp_iff.mp hw₂ j)

/-- A finite $L^2$-product `piLpOp B` of maximally monotone operators on heterogeneous real inner
product spaces $(Y_j)_{j \in \iota}$ is maximally monotone. -/
theorem isMaximalMonotone_piLpOp {B : ∀ j : ι, Y j → Set (Y j)}
    (hB : ∀ j : ι, IsMaximalMonotone (B j)) :
    IsMaximalMonotone (piLpOp B) := by
  rw [isMaximalMonotone_iff]
  refine ⟨isSetMonotone_piLpOp fun j ↦ (hB j).isSetMonotone, fun y u h ↦ ?_⟩
  classical
  by_contra hnot
  rw [mem_piLpOp_iff] at hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hcoord : ∀ i : ι, ∃ p : Y i × Y i, p.2 ∈ B i p.1 ∧
      (if u.ofLp i ∈ B i (y.ofLp i) then ⟪y.ofLp i - p.1, u.ofLp i - p.2⟫_ℝ = 0
        else ⟪y.ofLp i - p.1, u.ofLp i - p.2⟫_ℝ < 0) := fun i ↦ by
    by_cases hi : u.ofLp i ∈ B i (y.ofLp i)
    · exact ⟨(y.ofLp i, u.ofLp i), hi, by simp [hi]⟩
    · have hfail : ¬ ∀ ⦃z v : Y i⦄, v ∈ B i z → 0 ≤ ⟪y.ofLp i - z, u.ofLp i - v⟫_ℝ :=
        fun hmono ↦ hi ((hB i).mem_of_monotone hmono)
      push Not at hfail
      obtain ⟨z, v, hv, hlt⟩ := hfail
      exact ⟨(z, v), hv, by simp [hi, hlt]⟩
  choose p hp_mem hp_in using hcoord
  let z : PiLp 2 Y := WithLp.toLp 2 (fun i ↦ (p i).1)
  let v : PiLp 2 Y := WithLp.toLp 2 (fun i ↦ (p i).2)
  have hnonneg : 0 ≤ ⟪y - z, u - v⟫_ℝ := h (mem_piLpOp_iff.mpr hp_mem)
  have hterm_le : ∀ i : ι, ⟪y.ofLp i - z.ofLp i, u.ofLp i - v.ofLp i⟫_ℝ ≤ 0 := fun i ↦ by
    have hi := hp_in i
    by_cases hmem : u.ofLp i ∈ B i (y.ofLp i) <;> simp only [hmem, ↓reduceIte] at hi
    · exact hi.le
    · exact hi.le
  have hj₀_lt : ⟪y.ofLp j₀ - z.ofLp j₀, u.ofLp j₀ - v.ofLp j₀⟫_ℝ < 0 := by
    simpa [hj₀] using hp_in j₀
  have hsum_lt : ∑ i : ι, ⟪y.ofLp i - z.ofLp i, u.ofLp i - v.ofLp i⟫_ℝ < 0 := by
    simpa using Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j₀, Finset.mem_univ j₀, hj₀_lt⟩
  rw [PiLp.inner_apply] at hnonneg
  exact not_lt_of_ge hnonneg hsum_lt

/-- A finite $L^2$-product `piLpOp B` of paramonotone operators on heterogeneous real inner product
spaces $(Y_j)_{j \in \iota}$ is paramonotone. -/
theorem isParamonotone_piLpOp {B : ∀ j : ι, Y j → Set (Y j)}
    (hB : ∀ j : ι, IsParamonotone (B j)) :
    IsParamonotone (piLpOp B) := by
  rw [isParamonotone_iff]
  refine ⟨isSetMonotone_piLpOp fun j ↦ (hB j).isSetMonotone, fun x y u v hu hv h0 ↦ ?_⟩
  rw [PiLp.inner_apply] at h0
  have hnn : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ ⟪x.ofLp j - y.ofLp j, u.ofLp j - v.ofLp j⟫_ℝ := fun j _ ↦
    (isSetMonotone_iff.mp (hB j).isSetMonotone)
      (mem_piLpOp_iff.mp hu j) (mem_piLpOp_iff.mp hv j)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
  refine ⟨mem_piLpOp_iff.mpr fun j ↦ ?_, mem_piLpOp_iff.mpr fun j ↦ ?_⟩
  · exact ((isParamonotone_iff.mp (hB j)).2 (mem_piLpOp_iff.mp hu j) (mem_piLpOp_iff.mp hv j)
      (hall0 j (Finset.mem_univ j))).1
  · exact ((isParamonotone_iff.mp (hB j)).2 (mem_piLpOp_iff.mp hu j) (mem_piLpOp_iff.mp hv j)
      (hall0 j (Finset.mem_univ j))).2

end PiLpOpMonotone

section PiLpOpResolvent

variable {ι : Type*} [Finite ι] {Y : ι → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]

/-- For maximally monotone coordinate operators $(B_j)_{j \in \iota}$ and step size $\gamma > 0$,
the resolvent of `piLpOp B` evaluates coordinatewise as
$J_{\gamma B}(y) = (J_{\gamma B_j}(y_j))_{j \in \iota}$. -/
theorem resolvent_piLpOp {B : ∀ j : ι, Y j → Set (Y j)} (hB : ∀ j : ι, IsMaximalMonotone (B j))
    {γ : ℝ} (hγ : 0 < γ) (y : PiLp 2 Y) :
    resolvent (piLpOp B) γ y = WithLp.toLp 2 (fun j ↦ resolvent (B j) γ (y.ofLp j)) := by
  cases nonempty_fintype ι
  symm
  rw [(isMaximalMonotone_piLpOp hB).eq_resolvent_iff_mem hγ, mem_piLpOp_iff]
  intro j
  exact (hB j).sub_resolvent_mem hγ (y.ofLp j)

/-- Coordinatewise evaluation $\bigl(J_{\gamma B}(y)\bigr)_j = J_{\gamma B_j}(y_j)$ of the
resolvent of `piLpOp B` for $\gamma > 0$. -/
theorem resolvent_piLpOp_eq {B : ∀ j : ι, Y j → Set (Y j)} (hB : ∀ j : ι, IsMaximalMonotone (B j))
    {γ : ℝ} (hγ : 0 < γ) (y : PiLp 2 Y) (j : ι) :
    (resolvent (piLpOp B) γ y).ofLp j = resolvent (B j) γ (y.ofLp j) := by
  rw [resolvent_piLpOp hB hγ y]

end PiLpOpResolvent

/-! ### Primal Multi-Operator Inclusion Equivalence -/

section PrimalMultiOperator

variable {ι : Type*} [Fintype ι]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]

/-- Pointwise identity $L^*(B(L x)) = \sum_{j \in \iota} L_j^*(B_j(L_j x))$ for the product-space
composite operator. -/
theorem image_adjoint_piLpCLM_piLpOp (L : ∀ j : ι, X →L[ℝ] Y j) (B : ∀ j : ι, Y j → Set (Y j))
    (x : X) :
    (piLpCLM L).adjoint '' piLpOp B (piLpCLM L x) =
      opSum Finset.univ (fun j z ↦ (L j).adjoint '' B j (L j z)) x := by
  ext v
  simp only [mem_image, mem_piLpOp_iff, ofLp_piLpCLM_apply, adjoint_piLpCLM_apply, mem_opSum_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j ↦ (L j).adjoint (w.ofLp j), fun j ↦ ⟨w.ofLp j, hw j, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    choose w hw_mem hw_eq using hu
    refine ⟨WithLp.toLp 2 w, hw_mem, ?_⟩
    exact Finset.sum_congr rfl fun j _ ↦ hw_eq j

/-- The primal operator of $(A, \mathrm{piLpCLM}\,L, \mathrm{piLpOp}\,B)$ coincides with the
multi-operator sum $A + \sum_{j \in \iota} L_j^* B_j L_j$. -/
theorem primalOp_piLp (A : X → Set X) (L : ∀ j : ι, X →L[ℝ] Y j) (B : ∀ j : ι, Y j → Set (Y j)) :
    primalOp A (piLpCLM L) (piLpOp B) =
      opAdd A (opSum Finset.univ (fun j x ↦ (L j).adjoint '' B j (L j x))) := by
  rw [primalOp_def]
  congr 1
  funext x
  exact image_adjoint_piLpCLM_piLpOp L B x

/-- Equivalence between solving the product-space primal inclusion $0 \in A x + L^* B L x$ and
solving the multi-operator inclusion $0 \in A x + \sum_{j \in \iota} L_j^* B_j L_j x$. -/
theorem mem_primalSol_piLp_iff {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} {x : X} :
    x ∈ primalSol A (piLpCLM L) (piLpOp B) ↔
      (0 : X) ∈ opAdd A (opSum Finset.univ (fun j z ↦ (L j).adjoint '' B j (L j z))) x := by
  rw [primalSol_def, primalOp_piLp, mem_zeroSet_iff]

/-- Coordinate-tuple characterization of primal solutions: $x$ solves the product-space primal
problem if and only if there exist $y_j \in B_j(L_j x)$ for each $j \in \iota$ with
$-\sum_{j \in \iota} L_j^* y_j \in A x$. -/
theorem mem_primalSol_piLp_iff_exists {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} {x : X} :
    x ∈ primalSol A (piLpCLM L) (piLpOp B) ↔
      ∃ y : ∀ j : ι, Y j, (∀ j : ι, y j ∈ B j (L j x)) ∧
        -(∑ j : ι, (L j).adjoint (y j)) ∈ A x := by
  rw [mem_primalSol_iff]
  simp only [mem_piLpOp_iff, ofLp_piLpCLM_apply, adjoint_piLpCLM_apply]
  exact ⟨fun ⟨y, hy, hA⟩ ↦ ⟨y.ofLp, hy, hA⟩, fun ⟨y, hy, hA⟩ ↦ ⟨WithLp.toLp 2 y, hy, hA⟩⟩

end PrimalMultiOperator

/-! ### Product-Space Dual Inclusion, Paramonotone Primal Recovery, and Counterexample -/

section DualAndParamonotoneRecovery

variable {ι : Type*} [Fintype ι]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]

/-- Shared-witness membership characterization of the product-space dual solution set:
$y \in \mathrm{sol}(A, L, B)^*$ if and only if there exists a single primal vector
$x \in A^{-1}\bigl(-\sum_{j \in \iota} L_j^* y_j\bigr)$ satisfying $L_i x \in B_i^{-1}(y_i)$ for
all $i \in \iota$. -/
theorem mem_dualSol_piLp_iff_forall_mem {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} {y : PiLp 2 Y} :
    y ∈ dualSol A (piLpCLM L) (piLpOp B) ↔
      ∃ x ∈ opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))),
        ∀ i : ι, L i x ∈ opInv (B i) (y.ofLp i) := by
  rw [mem_dualSol_iff, adjoint_piLpCLM_apply, opInv_piLpOp]
  simp only [mem_piLpOp_iff, mem_opInv_iff, ofLp_piLpCLM_apply]

/-- Shared-witness set-difference characterization of the product-space dual solution set:
$y \in \mathrm{sol}(A, L, B)^*$ if and only if there exists
$x \in A^{-1}\bigl(-\sum_{j \in \iota} L_j^* y_j\bigr)$ such that
$0 \in B_i^{-1}(y_i) - \{L_i x\}$ for every $i \in \iota$. -/
theorem mem_dualSol_piLp_iff {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} {y : PiLp 2 Y} :
    y ∈ dualSol A (piLpCLM L) (piLpOp B) ↔
      ∃ x ∈ opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))),
        ∀ i : ι, (0 : Y i) ∈ opInv (B i) (y.ofLp i) - {L i x} := by
  rw [mem_dualSol_piLp_iff_forall_mem]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [mem_sub, mem_singleton_iff, exists_eq_left, sub_eq_zero, exists_eq_right]

/-- Every product-space dual solution satisfies the coordinatewise decoupled inclusions
$0 \in B_i^{-1}(y_i) - L_i\bigl(A^{-1}(-\sum_{j \in \iota} L_j^* y_j)\bigr)$ for all
$i \in \iota$. -/
theorem forall_zero_mem_sub_image_of_mem_dualSol_piLp {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} {y : PiLp 2 Y}
    (hy : y ∈ dualSol A (piLpCLM L) (piLpOp B)) (i : ι) :
    (0 : Y i) ∈ opInv (B i) (y.ofLp i) -
      L i '' opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))) := by
  obtain ⟨x, hxA, hB⟩ := mem_dualSol_piLp_iff_forall_mem.mp hy
  exact ⟨L i x, hB i, L i x, mem_image_of_mem (L i) hxA, sub_self _⟩

/-- When the index type $\iota$ is nonempty and $A^{-1}$ is at most single-valued, the
coordinatewise decoupled system
$(\forall i \in \iota)\; 0 \in B_i^{-1}(y_i) - L_i\bigl(A^{-1}(-\sum_{j \in \iota} L_j^* y_j)\bigr)$
is equivalent to $y \in \mathrm{sol}(A, L, B)^*$. -/
theorem mem_dualSol_piLp_iff_of_isAtMostSingleValued [Nonempty ι]
    {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j} {B : ∀ j : ι, Y j → Set (Y j)}
    (hA_inv : IsAtMostSingleValued (opInv A)) {y : PiLp 2 Y} :
    y ∈ dualSol A (piLpCLM L) (piLpOp B) ↔
      ∀ i : ι, (0 : Y i) ∈ opInv (B i) (y.ofLp i) -
        L i '' opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))) := by
  refine ⟨forall_zero_mem_sub_image_of_mem_dualSol_piLp, fun hall ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨_, _, _, ⟨x₀, hx₀, rfl⟩, _⟩ := mem_sub.mp (hall i₀)
  refine mem_dualSol_piLp_iff_forall_mem.mpr ⟨x₀, hx₀, fun i ↦ ?_⟩
  obtain ⟨z, hz, _, ⟨x, hx, rfl⟩, hzx⟩ := mem_sub.mp (hall i)
  have hxx₀ : x = x₀ := (isAtMostSingleValued_iff.mp hA_inv) _ hx hx₀
  rw [← hxx₀, ← sub_eq_zero.mp hzx]
  exact hz

/-- Set-level decomposition of the dual-to-primal fiber
$L^{-1}(B^{-1} y) \cap A^{-1}(-L^* y) =
\bigl(\bigcap_{i \in \iota} L_i^{-1}(B_i^{-1} y_i)\bigr) \cap
A^{-1}\bigl(-\sum_{j \in \iota} L_j^* y_j\bigr)$. -/
theorem preimage_piLpCLM_opInv_piLpOp_inter_eq (A : X → Set X) (L : ∀ j : ι, X →L[ℝ] Y j)
    (B : ∀ j : ι, Y j → Set (Y j)) (y : PiLp 2 Y) :
    (piLpCLM L) ⁻¹' opInv (piLpOp B) y ∩ opInv A (-(piLpCLM L).adjoint y) =
      (⋂ i : ι, L i ⁻¹' opInv (B i) (y.ofLp i)) ∩
        opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, opInv_piLpOp, mem_piLpOp_iff, ofLp_piLpCLM_apply,
    adjoint_piLpCLM_apply, mem_iInter]

/-- **Paramonotone primal solution recovery on product spaces**: if $A$ and each $B_j$ are
paramonotone and $y \in \mathrm{sol}(A, L, B)^*$ solves the product-space dual inclusion, then the
entire primal solution set equals
$L^{-1}(B^{-1} y) \cap A^{-1}(-L^* y) =
\bigl(\bigcap_{i \in \iota} L_i^{-1}(B_i^{-1} y_i)\bigr) \cap
A^{-1}\bigl(-\sum_{j \in \iota} L_j^* y_j\bigr)$. -/
theorem primalSol_piLp_eq_iInter_of_mem_dualSol {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} (hA : IsParamonotone A) (hB : ∀ j : ι, IsParamonotone (B j))
    {y : PiLp 2 Y} (hy : y ∈ dualSol A (piLpCLM L) (piLpOp B)) :
    primalSol A (piLpCLM L) (piLpOp B) =
        (piLpCLM L) ⁻¹' opInv (piLpOp B) y ∩ opInv A (-(piLpCLM L).adjoint y) ∧
      (piLpCLM L) ⁻¹' opInv (piLpOp B) y ∩ opInv A (-(piLpCLM L).adjoint y) =
        (⋂ i : ι, L i ⁻¹' opInv (B i) (y.ofLp i)) ∩
          opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))) :=
  ⟨primalSol_eq_preimage_inter_of_mem_dualSol hA (isParamonotone_piLpOp hB) hy,
    preimage_piLpCLM_opInv_piLpOp_inter_eq A L B y⟩

/-- When $\iota$ is nonempty, $A$ and each $B_j$ are paramonotone, and $A^{-1}$ is at most
single-valued, any tuple $y$ solving the coordinatewise system
$(\forall i \in \iota)\; 0 \in B_i^{-1}(y_i) - L_i\bigl(A^{-1}(-\sum_{j \in \iota} L_j^* y_j)\bigr)$
recovers the primal solution set via
$\bigl(\bigcap_{i \in \iota} L_i^{-1}(B_i^{-1} y_i)\bigr) \cap
A^{-1}\bigl(-\sum_{j \in \iota} L_j^* y_j\bigr)$. -/
theorem primalSol_piLp_eq_iInter_of_isAtMostSingleValued [Nonempty ι]
    {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j} {B : ∀ j : ι, Y j → Set (Y j)}
    (hA : IsParamonotone A) (hB : ∀ j : ι, IsParamonotone (B j))
    (hA_inv : IsAtMostSingleValued (opInv A)) {y : PiLp 2 Y}
    (hy : ∀ i : ι, (0 : Y i) ∈ opInv (B i) (y.ofLp i) -
      L i '' opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j)))) :
    primalSol A (piLpCLM L) (piLpOp B) =
      (⋂ i : ι, L i ⁻¹' opInv (B i) (y.ofLp i)) ∩
        opInv A (-(∑ j : ι, (L j).adjoint (y.ofLp j))) := by
  have hy_dual := (mem_dualSol_piLp_iff_of_isAtMostSingleValued hA_inv).mpr hy
  obtain ⟨h₁, h₂⟩ := primalSol_piLp_eq_iInter_of_mem_dualSol hA hB hy_dual
  exact h₁.trans h₂

end DualAndParamonotoneRecovery

section DualCoordCounterexample

/-- Counterexample on $X = \mathbb{R}$ and $Y_1 = Y_2 = \mathbb{R}$ (`ι = Fin 2`) showing that when
$A^{-1}$ is multi-valued, the decoupled coordinatewise inclusions
$(\forall i)\; 0 \in B_i^{-1}(y_i) - L_i\bigl(A^{-1}(-\sum_j L_j^* y_j)\bigr)$ are strictly weaker
than $y \in \mathrm{sol}(A, L, B)^*$ and fail to recover the primal solution set even when $A$ and
every $B_i$ are maximally monotone and paramonotone: for $A = 0$, $B_i = \mathrm{Id}_{\mathbb{R}}$,
$L_i = \mathrm{Id}_{\mathbb{R}}$, and $y = (1, -1)$, the primal solution set is $\{0\}$ and $y$
satisfies the coordinatewise inclusions, yet $y \notin \mathrm{sol}(A, L, B)^*$ and
$\bigl(\bigcap_i L_i^{-1} B_i^{-1}(y_i)\bigr) \cap A^{-1}\bigl(-\sum_j L_j^* y_j\bigr) =
\varnothing \neq \mathrm{sol}(A, L, B)$. -/
theorem dualSol_piLp_coord_system_counterexample :
    let L : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
    let B : ∀ _ : Fin 2, ℝ → Set ℝ := fun _ ↦ ofFun (id : ℝ → ℝ)
    let y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, -1]
    IsMaximalMonotone A ∧
      (∀ i : Fin 2, IsMaximalMonotone (B i)) ∧
      IsParamonotone A ∧
      (∀ i : Fin 2, IsParamonotone (B i)) ∧
      primalSol A (piLpCLM L) (piLpOp B) = {0} ∧
      (∀ i : Fin 2, (0 : ℝ) ∈ opInv (B i) (y.ofLp i) -
        L i '' opInv A (-(∑ j : Fin 2, (L j).adjoint (y.ofLp j)))) ∧
      y ∉ dualSol A (piLpCLM L) (piLpOp B) ∧
      (⋂ i : Fin 2, L i ⁻¹' opInv (B i) (y.ofLp i)) ∩
        opInv A (-(∑ j : Fin 2, (L j).adjoint (y.ofLp j))) = ∅ ∧
      (⋂ i : Fin 2, L i ⁻¹' opInv (B i) (y.ofLp i)) ∩
        opInv A (-(∑ j : Fin 2, (L j).adjoint (y.ofLp j))) ≠
          primalSol A (piLpCLM L) (piLpOp B) := by
  dsimp only
  have hA_para : IsParamonotone (ofFun (0 : ℝ → ℝ)) := by
    rw [isParamonotone_iff]
    refine ⟨isMaximalMonotone_zero.isSetMonotone, fun _ _ _ _ h₁ h₂ _ ↦ ?_⟩
    rw [mem_ofFun_iff] at h₁ h₂ ⊢
    exact ⟨h₂, h₁⟩
  have hZ : primalSol (ofFun (0 : ℝ → ℝ))
      (piLpCLM (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ ℝ))
      (piLpOp (fun _ : Fin 2 ↦ ofFun (id : ℝ → ℝ))) = {0} := by
    ext x
    rw [mem_primalSol_piLp_iff_exists, mem_singleton_iff]
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, mem_ofFun_iff, id_eq,
      Fin.sum_univ_two, Pi.zero_apply]
    constructor
    · rintro ⟨w, hw, hsum⟩
      have h0 := hw 0
      have h1 := hw 1
      linarith
    · rintro rfl
      exact ⟨0, fun _ ↦ rfl, by norm_num⟩
  have hcoord : ∀ i : Fin 2,
      (0 : ℝ) ∈ opInv (ofFun (id : ℝ → ℝ))
          ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp i) -
        (ContinuousLinearMap.id ℝ ℝ) '' opInv (ofFun (0 : ℝ → ℝ))
          (-(∑ j : Fin 2, (ContinuousLinearMap.id ℝ ℝ).adjoint
            ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp j))) := fun i ↦ by
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum0 : -((1 : ℝ) + -1) = 0 := by norm_num
    rw [hsum0]
    refine ⟨(![1, -1] : Fin 2 → ℝ) i, ?_, (![1, -1] : Fin 2 → ℝ) i, ?_, sub_self _⟩
    · simp
    · exact ⟨(![1, -1] : Fin 2 → ℝ) i, rfl, rfl⟩
  have hnot_dual : (WithLp.toLp 2 ![1, -1] : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∉
      dualSol (ofFun (0 : ℝ → ℝ))
        (piLpCLM (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ ℝ))
        (piLpOp (fun _ : Fin 2 ↦ ofFun (id : ℝ → ℝ))) := by
    rw [mem_dualSol_piLp_iff_forall_mem]
    rintro ⟨x, -, hx⟩
    have hx0 : x = 1 := by simpa using (hx 0).symm
    have hx1 : x = -1 := by simpa using (hx 1).symm
    linarith
  have hinter_empty :
      (⋂ i : Fin 2, (ContinuousLinearMap.id ℝ ℝ) ⁻¹'
        opInv (ofFun (id : ℝ → ℝ)) ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp i)) ∩
      opInv (ofFun (0 : ℝ → ℝ)) (-(∑ j : Fin 2, (ContinuousLinearMap.id ℝ ℝ).adjoint
        ((WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp j))) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx_inter, -⟩
    rw [mem_iInter] at hx_inter
    have hx0 : x = 1 := by simpa using (hx_inter 0).symm
    have hx1 : x = -1 := by simpa using (hx_inter 1).symm
    linarith
  refine ⟨isMaximalMonotone_zero, fun _ ↦ isMaximalMonotone_ofFun_id, hA_para,
    fun _ ↦ isParamonotone_ofFun_id, hZ, hcoord, hnot_dual, hinter_empty, ?_⟩
  rw [hinter_empty, hZ]
  exact (singleton_nonempty (0 : ℝ)).ne_empty.symm

end DualCoordCounterexample

/-! ### Multi-Set Split Convex Feasibility via Normal Cone Operators -/

section PiLpSetDefs

variable {ι : Type*} {Y : ι → Type*}

/-- Coordinatewise Cartesian product $\prod_{j \in \iota} V_j$ inside `PiLp 2 Y`. -/
def piLpSet (V : ∀ j : ι, Set (Y j)) : Set (PiLp 2 Y) :=
  {y | ∀ j : ι, y.ofLp j ∈ V j}

theorem piLpSet_def (V : ∀ j : ι, Set (Y j)) :
    piLpSet V = {y | ∀ j : ι, y.ofLp j ∈ V j} := rfl

@[simp, grind =]
theorem mem_piLpSet_iff {V : ∀ j : ι, Set (Y j)} {y : PiLp 2 Y} :
    y ∈ piLpSet V ↔ ∀ j : ι, y.ofLp j ∈ V j := Iff.rfl

end PiLpSetDefs

section PiLpSetTopology

variable {ι : Type*} {X : Type*} {Y : ι → Type*}

/-- Preimage of a product set `piLpSet V` under `piLpCLM L` equals the intersection
$\bigcap_{j \in \iota} L_j^{-1}(V_j)$. -/
theorem preimage_piLpCLM_piLpSet [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)] [∀ j, TopologicalSpace (Y j)]
    (L : ∀ j : ι, X →L[ℝ] Y j) (V : ∀ j : ι, Set (Y j)) :
    (piLpCLM L) ⁻¹' piLpSet V = ⋂ j : ι, L j ⁻¹' V j := by
  ext x
  simp only [mem_preimage, mem_piLpSet_iff, ofLp_piLpCLM_apply, mem_iInter]

/-- Over a finite index type $\iota$, the interior of `piLpSet V` in `PiLp 2 Y` equals the product
of the coordinatewise interiors `piLpSet (fun j ↦ interior (V j))`. -/
theorem interior_piLpSet [Finite ι] [∀ j, TopologicalSpace (Y j)] (V : ∀ j : ι, Set (Y j)) :
    interior (piLpSet V) = piLpSet (fun j ↦ interior (V j)) := by
  refine Subset.antisymm (fun y hy ↦ mem_piLpSet_iff.mpr fun j ↦ ?_) ?_
  · refine interior_maximal
      (by rintro _ ⟨z, hz, rfl⟩; exact mem_piLpSet_iff.mp (interior_subset hz) j)
      (PiLp.isOpenMap_apply 2 Y j _ isOpen_interior)
      (mem_image_of_mem (fun f : PiLp 2 Y ↦ f j) hy)
  · have hopen : IsOpen (piLpSet (fun j ↦ interior (V j))) := by
      have heq : piLpSet (fun j ↦ interior (V j)) =
          ⋂ j : ι, (fun f : PiLp 2 Y ↦ f j) ⁻¹' interior (V j) := by
        ext y
        simp only [mem_piLpSet_iff, mem_iInter, mem_preimage]
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_interior.preimage (PiLp.continuous_apply 2 Y j)
    exact interior_maximal
      (fun y hy ↦ mem_piLpSet_iff.mpr fun j ↦ interior_subset (mem_piLpSet_iff.mp hy j)) hopen

end PiLpSetTopology

section PiLpSetNormalCone

variable {ι : Type*} [Fintype ι]
  {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]

/-- The convex normal cone of a finite $L^2$-product set `piLpSet V` decomposes coordinatewise:
$N_{\prod_j V_j} = \prod_{j \in \iota} N_{V_j}$. -/
theorem convexNormalCone_piLpSet (V : ∀ j : ι, Set (Y j)) :
    convexNormalCone (piLpSet V) = piLpOp (fun j ↦ convexNormalCone (V j)) := by
  classical
  funext y
  by_cases hy : y ∈ piLpSet V
  · ext w
    simp only [mem_convexNormalCone_iff, mem_piLpOp_iff, hy, true_and]
    constructor
    · intro hw j
      refine ⟨mem_piLpSet_iff.mp hy j, fun vj hvj ↦ ?_⟩
      let z : PiLp 2 Y := WithLp.toLp 2 (Function.update y.ofLp j vj)
      have hz : z ∈ piLpSet V := mem_piLpSet_iff.mpr fun k ↦ by
        dsimp only [z]
        rcases eq_or_ne k j with rfl | hne
        · simpa using hvj
        · simp [Function.update_of_ne hne, mem_piLpSet_iff.mp hy k]
      have hineq := hw z hz
      rw [PiLp.inner_apply, Finset.sum_eq_single j] at hineq
      · simpa [z] using hineq
      · intro k _ hne
        simp [z, Function.update_of_ne hne]
      · intro hj_not
        exact False.elim (hj_not (Finset.mem_univ j))
    · intro hw z hz
      rw [PiLp.inner_apply]
      exact Finset.sum_nonpos fun j _ ↦ (hw j).2 (z.ofLp j) (mem_piLpSet_iff.mp hz j)
  · rw [convexNormalCone_of_notMem hy]
    rw [mem_piLpSet_iff] at hy
    push Not at hy
    obtain ⟨j₀, hj₀⟩ := hy
    ext w
    simp only [mem_empty_iff_false, mem_piLpOp_iff, false_iff]
    intro hw
    exact hj₀ (mem_convexNormalCone_iff.mp (hw j₀)).1

/-- When `piLpSet V` is nonempty and each $V_j$ is closed under positive scalar multiplication, the
polar cone of `piLpSet V` equals `piLpSet (fun j ↦ Metric.polarCone (V j))`. -/
theorem polarCone_piLpSet_of_cone {V : ∀ j : ι, Set (Y j)} (hV_ne : (piLpSet V).Nonempty)
    (hV_cone : ∀ j : ι, ∀ v ∈ V j, ∀ c : ℝ, 0 < c → c • v ∈ V j) :
    Metric.polarCone (piLpSet V) = piLpSet (fun j ↦ Metric.polarCone (V j)) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hV_ne
  ext y
  simp only [Metric.mem_polarCone_iff, mem_piLpSet_iff]
  constructor
  · intro hy j vj hvj
    by_contra hpos
    push Not at hpos
    let S : ℝ := ∑ k ∈ Finset.univ.erase j, ⟪y.ofLp k, w₀.ofLp k⟫_ℝ
    let c : ℝ := (max (-S) 0 + 1) / ⟪y.ofLp j, vj⟫_ℝ
    have hc : 0 < c := div_pos (by positivity) hpos
    let z : PiLp 2 Y := WithLp.toLp 2 (Function.update w₀.ofLp j (c • vj))
    have hz : z ∈ piLpSet V := mem_piLpSet_iff.mpr fun k ↦ by
      dsimp only [z]
      rcases eq_or_ne k j with rfl | hne
      · simpa using hV_cone k vj hvj c hc
      · simp [Function.update_of_ne hne, mem_piLpSet_iff.mp hw₀ k]
    have hineq := hy z hz
    rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hineq
    have hhead : ⟪y.ofLp j, z.ofLp j⟫_ℝ = c * ⟪y.ofLp j, vj⟫_ℝ := by
      simp [z, real_inner_smul_right]
    have htail : ∑ k ∈ Finset.univ.erase j, ⟪y.ofLp k, z.ofLp k⟫_ℝ = S := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp [z, Function.update_of_ne hne]
    rw [hhead, htail] at hineq
    have hmul : c * ⟪y.ofLp j, vj⟫_ℝ = max (-S) 0 + 1 := div_mul_cancel₀ _ hpos.ne'
    have hle : -S ≤ max (-S) 0 := le_max_left _ _
    linarith
  · intro hy v hv
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun j _ ↦ hy j (v.ofLp j) ( hv j)

end PiLpSetNormalCone

section MultiSetFeasibility

variable {ι : Type*} [Fintype ι]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]

/-- For $A = N_U$ and $B_j = N_{V_j}$, the product-space primal solution set equals the multi-set
split feasibility set $U \cap \bigcap_{j \in \iota} L_j^{-1}(V_j)$. -/
theorem primalSol_piLp_convexNormalCone (U : Set X) (L : ∀ j : ι, X →L[ℝ] Y j)
    (V : ∀ j : ι, Set (Y j)) :
    primalSol (convexNormalCone U) (piLpCLM L) (piLpOp fun j ↦ convexNormalCone (V j)) =
      U ∩ ⋂ j : ι, L j ⁻¹' V j := by
  rw [← convexNormalCone_piLpSet, primalSol_convexNormalCone, preimage_piLpCLM_piLpSet]

/-- When $U \cap \bigcap_{j \in \iota} L_j^{-1}(V_j) \neq \varnothing$, the dual solution set of
$(N_U, \mathrm{piLpCLM}\,L, \prod_j N_{V_j})$ equals $N_{V - L(U)}(0)$ where
$V = \prod_{j \in \iota} V_j$. -/
theorem dualSol_piLp_convexNormalCone {U : Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {V : ∀ j : ι, Set (Y j)} (hUV : (U ∩ ⋂ j : ι, L j ⁻¹' V j).Nonempty) :
    dualSol (convexNormalCone U) (piLpCLM L) (piLpOp fun j ↦ convexNormalCone (V j)) =
      convexNormalCone (piLpSet V - piLpCLM L '' U) 0 := by
  rw [← preimage_piLpCLM_piLpSet] at hUV
  rw [← convexNormalCone_piLpSet]
  exact (dualSol_convexNormalCone hUV).1

/-- Closure form $K = N_{\overline{V - L(U)}}(0)$ of the product-space feasibility dual solution set
when $U \cap \bigcap_{j \in \iota} L_j^{-1}(V_j) \neq \varnothing$. -/
theorem dualSol_piLp_convexNormalCone_eq_closure {U : Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {V : ∀ j : ι, Set (Y j)} (hUV : (U ∩ ⋂ j : ι, L j ⁻¹' V j).Nonempty) :
    dualSol (convexNormalCone U) (piLpCLM L) (piLpOp fun j ↦ convexNormalCone (V j)) =
      convexNormalCone (closure (piLpSet V - piLpCLM L '' U)) 0 := by
  rw [← preimage_piLpCLM_piLpSet] at hUV
  rw [← convexNormalCone_piLpSet]
  exact dualSol_convexNormalCone_eq_closure hUV

/-- When $U \cap \bigcap_{j \in \iota} L_j^{-1}(V_j) \neq \varnothing$ and $U$ and every $V_j$ are
cones, the dual solution set equals
$\bigl(\prod_{j \in \iota} V_j^\ominus\bigr) \cap L^{-*}(U^\oplus)$. -/
theorem dualSol_piLp_convexNormalCone_of_cone {U : Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {V : ∀ j : ι, Set (Y j)} (hUV : (U ∩ ⋂ j : ι, L j ⁻¹' V j).Nonempty)
    (hU : ∀ u ∈ U, ∀ c : ℝ, 0 < c → c • u ∈ U)
    (hV : ∀ j : ι, ∀ v ∈ V j, ∀ c : ℝ, 0 < c → c • v ∈ V j) :
    dualSol (convexNormalCone U) (piLpCLM L) (piLpOp fun j ↦ convexNormalCone (V j)) =
      piLpSet (fun j ↦ Metric.polarCone (V j)) ∩
        (piLpCLM L).adjoint ⁻¹' (ProperCone.innerDual U : Set X) := by
  rw [← preimage_piLpCLM_piLpSet] at hUV
  obtain ⟨z, hzU, hLzV⟩ := hUV
  have hV_prod_cone : ∀ v ∈ piLpSet V, ∀ c : ℝ, 0 < c → c • v ∈ piLpSet V :=
    fun v hv c hc ↦ mem_piLpSet_iff.mpr fun j ↦ hV j (v.ofLp j) (mem_piLpSet_iff.mp hv j) c hc
  rw [← convexNormalCone_piLpSet,
    dualSol_convexNormalCone_of_cone ⟨z, hzU, hLzV⟩ hU hV_prod_cone,
    polarCone_piLpSet_of_cone ⟨piLpCLM L z, hLzV⟩ hV]

/-- Specialization of multi-cone EFPR duality to bundled proper cones `U : ProperCone ℝ X` and
`V : ∀ j : ι, ProperCone ℝ (Y j)`. -/
theorem dualSol_piLp_convexNormalCone_properCone (U : ProperCone ℝ X) (L : ∀ j : ι, X →L[ℝ] Y j)
    (V : ∀ j : ι, ProperCone ℝ (Y j)) :
    dualSol (convexNormalCone (U : Set X)) (piLpCLM L)
        (piLpOp fun j ↦ convexNormalCone (V j : Set (Y j))) =
      piLpSet (fun j ↦ Metric.polarCone (V j : Set (Y j))) ∩
        (piLpCLM L).adjoint ⁻¹' (ProperCone.innerDual (U : Set X) : Set X) := by
  refine dualSol_piLp_convexNormalCone_of_cone
    ⟨0, zero_mem U, mem_iInter.mpr fun j ↦ by simp [zero_mem (V j)]⟩
    (fun u hu c hc ↦ Submodule.smul_mem U.toSubmodule (⟨c, hc.le⟩ : NNReal) hu)
    (fun j v hv c hc ↦ Submodule.smul_mem (V j).toSubmodule (⟨c, hc.le⟩ : NNReal) hv)

/-- For linear subspaces $U \subseteq X$ and $V_j \subseteq Y_j$, the dual solution set of
$(N_U, \mathrm{piLpCLM}\,L, \prod_j N_{V_j})$ equals
$\bigl(\prod_{j \in \iota} V_j^\perp\bigr) \cap L^{-*}(U^\perp)$. -/
theorem dualSol_piLp_convexNormalCone_submodule (U : Submodule ℝ X) (L : ∀ j : ι, X →L[ℝ] Y j)
    (V : ∀ j : ι, Submodule ℝ (Y j)) :
    dualSol (convexNormalCone (U : Set X)) (piLpCLM L)
        (piLpOp fun j ↦ convexNormalCone (V j : Set (Y j))) =
      piLpSet (fun j ↦ ((V j)ᗮ : Set (Y j))) ∩ (piLpCLM L).adjoint ⁻¹' (Uᗮ : Set X) := by
  rw [dualSol_piLp_convexNormalCone_of_cone
      ⟨0, U.zero_mem, mem_iInter.mpr fun j ↦ by simp [(V j).zero_mem]⟩
      (fun u hu c _ ↦ U.smul_mem c hu)
      (fun j v hv c _ ↦ (V j).smul_mem c hv),
    coe_innerDual_eq_neg_polarCone, Metric.polarCone_submodule]
  have hneg : -(Uᗮ : Set X) = (Uᗮ : Set X) := by
    ext x
    rw [Set.mem_neg, SetLike.mem_coe, SetLike.mem_coe, Submodule.neg_mem_iff]
  have hV : (fun j : ι ↦ Metric.polarCone (V j : Set (Y j))) =
      fun j : ι ↦ ((V j)ᗮ : Set (Y j)) := by
    funext j
    exact Metric.polarCone_submodule (V j)
  rw [hneg, hV]

/-- If there exists $u \in U$ such that $L_j u \in \mathrm{int}(V_j)$ for every $j \in \iota$, then
the dual solution set of $(N_U, \mathrm{piLpCLM}\,L, \prod_j N_{V_j})$ collapses to $\{0\}$. -/
theorem dualSol_piLp_convexNormalCone_eq_singleton_zero {U : Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {V : ∀ j : ι, Set (Y j)} (h : (U ∩ ⋂ j : ι, L j ⁻¹' interior (V j)).Nonempty) :
    dualSol (convexNormalCone U) (piLpCLM L) (piLpOp fun j ↦ convexNormalCone (V j)) = {0} := by
  obtain ⟨u, huU, huInt⟩ := h
  rw [← convexNormalCone_piLpSet]
  apply dualSol_convexNormalCone_eq_singleton_zero_of_interior_inter
  refine ⟨piLpCLM L u, ?_, mem_image_of_mem (piLpCLM L) huU⟩
  rw [interior_piLpSet, mem_piLpSet_iff]
  intro j
  exact mem_iInter.mp huInt j

end MultiSetFeasibility

/-! ### Product-Space Chambolle–Pock Operator and Fixed-Point Characterization -/

section ProductChambollePock

variable {ι : Type*} [Fintype ι]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]

/-- Primal update $x^+ = J_{\sigma A}\bigl(x - \sigma \sum_{j \in \iota} L_j^* y_j\bigr)$ of the
product-space Chambolle–Pock operator. -/
theorem chambollePockOp_piLp_fst (A : X → Set X) (L : ∀ j : ι, X →L[ℝ] Y j)
    (B : ∀ j : ι, Y j → Set (Y j)) (σ τ : ℝ) (x : X) (y : PiLp 2 Y) :
    (chambollePockOp A (piLpCLM L) (piLpOp B) σ τ (x, y)).1 =
      resolvent A σ (x - σ • ∑ j : ι, (L j).adjoint (y.ofLp j)) := by
  rw [chambollePockOp_fst, adjoint_piLpCLM_apply]

/-- Dual `PiLp 2 Y` update of the product-space Chambolle–Pock operator for maximally monotone
$(B_j)_{j \in \iota}$ and step size $\tau > 0$. -/
theorem chambollePockOp_piLp_snd (A : X → Set X) (L : ∀ j : ι, X →L[ℝ] Y j)
    {B : ∀ j : ι, Y j → Set (Y j)} (hB : ∀ j : ι, IsMaximalMonotone (B j))
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : X) (y : PiLp 2 Y) :
    (chambollePockOp A (piLpCLM L) (piLpOp B) σ τ (x, y)).2 =
      WithLp.toLp 2 (fun j ↦ resolvent (opInv (B j)) τ
        (y.ofLp j + τ • L j ((2 : ℝ) •
          resolvent A σ (x - σ • ∑ k : ι, (L k).adjoint (y.ofLp k)) - x))) := by
  rw [chambollePockOp_snd, adjoint_piLpCLM_apply, opInv_piLpOp,
    resolvent_piLpOp (fun j ↦ (hB j).opInv) hτ]
  rfl

/-- Coordinatewise dual update
$y_j^+ = J_{\tau B_j^{-1}}\bigl(y_j + \tau L_j(2 x^+ - x)\bigr)$ of the product-space
Chambolle–Pock operator for maximally monotone $(B_j)_{j \in \iota}$ and $\tau > 0$. -/
theorem chambollePockOp_piLp_snd_apply (A : X → Set X) (L : ∀ j : ι, X →L[ℝ] Y j)
    {B : ∀ j : ι, Y j → Set (Y j)} (hB : ∀ j : ι, IsMaximalMonotone (B j))
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : X) (y : PiLp 2 Y) (j : ι) :
    ((chambollePockOp A (piLpCLM L) (piLpOp B) σ τ (x, y)).2).ofLp j =
      resolvent (opInv (B j)) τ
        (y.ofLp j + τ • L j ((2 : ℝ) •
          resolvent A σ (x - σ • ∑ k : ι, (L k).adjoint (y.ofLp k)) - x)) := by
  rw [chambollePockOp_piLp_snd A L hB σ hτ x y]

/-- Full primal-dual evaluation formula for the product-space Chambolle–Pock operator when each
$B_j$ is maximally monotone and $\tau > 0$. -/
theorem chambollePockOp_piLp_apply (A : X → Set X) (L : ∀ j : ι, X →L[ℝ] Y j)
    {B : ∀ j : ι, Y j → Set (Y j)} (hB : ∀ j : ι, IsMaximalMonotone (B j))
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : X) (y : PiLp 2 Y) :
    chambollePockOp A (piLpCLM L) (piLpOp B) σ τ (x, y) =
      let xPlus := resolvent A σ (x - σ • ∑ k : ι, (L k).adjoint (y.ofLp k))
      (xPlus, WithLp.toLp 2 (fun j ↦ resolvent (opInv (B j)) τ
        (y.ofLp j + τ • L j ((2 : ℝ) • xPlus - x)))) :=
  Prod.ext (chambollePockOp_piLp_fst A L B σ τ x y) (chambollePockOp_piLp_snd A L hB σ hτ x y)

/-- Pointwise fixed-point characterization of the product-space Chambolle–Pock operator: for
maximally monotone $A$ and $(B_j)_{j \in \iota}$ and positive step sizes $\sigma, \tau > 0$,
$(x, y)$ is fixed by `chambollePockOp A (piLpCLM L) (piLpOp B) σ τ` if and only if
$-\sum_{j \in \iota} L_j^* y_j \in A x$ and $y_j \in B_j(L_j x)$ for every $j \in \iota$. -/
theorem mem_fixedPoints_chambollePockOp_piLp_iff {A : X → Set X} {L : ∀ j : ι, X →L[ℝ] Y j}
    {B : ∀ j : ι, Y j → Set (Y j)} (hA : IsMaximalMonotone A)
    (hB : ∀ j : ι, IsMaximalMonotone (B j)) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {x : X} {y : PiLp 2 Y} :
    (x, y) ∈ Function.fixedPoints (chambollePockOp A (piLpCLM L) (piLpOp B) σ τ) ↔
      -(∑ j : ι, (L j).adjoint (y.ofLp j)) ∈ A x ∧ ∀ j : ι, y.ofLp j ∈ B j (L j x) := by
  rw [mem_fixedPoints_chambollePockOp_iff hA (isMaximalMonotone_piLpOp hB) hσ hτ,
    mem_saddleSet_iff, adjoint_piLpCLM_apply, mem_piLpOp_iff]
  simp only [ofLp_piLpCLM_apply]

/-- Rectangular decomposition of product-space Chambolle–Pock fixed points when $A$ and every $B_j$
are maximally monotone and paramonotone and $\sigma, \tau > 0$. -/
theorem fixedPoints_chambollePockOp_piLp_of_isParamonotone {A : X → Set X}
    (L : ∀ j : ι, X →L[ℝ] Y j) {B : ∀ j : ι, Y j → Set (Y j)}
    (hA_max : IsMaximalMonotone A) (hB_max : ∀ j : ι, IsMaximalMonotone (B j))
    (hA_para : IsParamonotone A) (hB_para : ∀ j : ι, IsParamonotone (B j))
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Function.fixedPoints (chambollePockOp A (piLpCLM L) (piLpOp B) σ τ) =
      primalSol A (piLpCLM L) (piLpOp B) ×ˢ dualSol A (piLpCLM L) (piLpOp B) :=
  fixedPoints_chambollePockOp_of_isParamonotone (piLpCLM L) hA_max
    (isMaximalMonotone_piLpOp hB_max) hA_para (isParamonotone_piLpOp hB_para) hσ hτ

end ProductChambollePock

end Papers.arxiv_2412_11880
