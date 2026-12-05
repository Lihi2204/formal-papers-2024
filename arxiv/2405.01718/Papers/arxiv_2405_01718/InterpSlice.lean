module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.BellmanProperties

/-!
# Perspective Linear Interpolation Slice, Rescaling Identities, and Properties P1–P2

Analytical theory of the perspective linear interpolation operator $\mathcal{I}_x[V]$
(Equation (9)), rescaling identities between normalized and unnormalized Bellman operators, and
Properties P1–P2 (monotonicity and translation invariance) for $\mathbf{T}_{\mathcal{I}}$
(`\eqref{eq:IEBO}`) from Section 4 of Xinyi Ni and Lifeng Lai, *Robust
Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk* (`arXiv:2405.01718v1`):

1. **Perspective linear interpolation $\mathcal{I}_x[V]$ (Equation (9))**:
   - Exact cell secant formula (`ncvarInterpSlice_eq_secant`), node exactness
     (`ncvarInterpSlice_pt`), and vanishing at nonpositive arguments (`ncvarInterpSlice_zero`,
     `ncvarInterpSlice_of_nonpos`).
   - Monotonicity (`ncvarInterpSlice_mono`), linearity under constant value shifts
     (`ncvarInterpSlice_add_const`), linear-weight difference bound
     (`abs_ncvarInterpSlice_sub_le_mul`), perspective concavity preservation
     (`concaveOn_ncvarInterpSlice`, `IsNCVaRInitValue.concaveOn_ncvarInterpSlice`), and
     $2 L \cdot G.\mathrm{mesh}$ Lipschitz approximation (`abs_ncvarInterpSlice_sub_self_le`).
2. **Rescaling identities and Properties P1–P2 of $\mathbf{T}_{\mathcal{I}}$ (`\eqref{eq:IEBO}`)**:
   - Exact rescaling identities (`normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal`,
     `normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal`).
   - **P1 Monotonicity**: `interpNCVaRBellmanActionVal_mono`, `interpNCVaRBellmanOp_mono`,
     `normInterpNCVaRBellmanActionVal_mono`, `normInterpNCVaRBellmanOp_mono`.
   - **P2 Translation invariance**: `interpNCVaRBellmanActionVal_add_const`,
     `interpNCVaRBellmanOp_add_const`, `normInterpNCVaRBellmanActionVal_add_const`,
     `normInterpNCVaRBellmanOp_add_const`.

## Source correspondence

* Section 4: Assumption `\label{asu:iniv}`, Equation (9), and
  Equation (10) / `\eqref{eq:IEBO}` (P1–P2).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

/-! ### 1. Perspective Linear Interpolation $\mathcal{I}_x[V]$ (Equation (9)) -/

section PerspectiveLinearInterp

/-- **Equation (9) cell secant formula**: for every cell index $i \in \mathrm{Fin}(N + 1)$ and
$u \in [y_i, y_{i+1}]$, `ncvarInterpSlice G V x u` equals the affine secant interpolant of
$y \mapsto y V(x, y)$ across $[y_i, y_{i+1}]$. -/
theorem ncvarInterpSlice_eq_secant {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) {i : Fin (N + 1)} {u : ℝ}
    (hu : u ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ)) :
    ncvarInterpSlice G V x u =
      G.pt i.castSucc * V x (G.pt i.castSucc) +
        ((G.pt i.succ * V x (G.pt i.succ) - G.pt i.castSucc * V x (G.pt i.castSucc)) /
          (G.pt i.succ - G.pt i.castSucc)) *
          (u - G.pt i.castSucc) := by
  rw [ncvarInterpSlice_eq_piecewiseLinearInterp_mul, piecewiseLinearInterp_eq_cell G _ hu]

/-- Node exactness of $\mathcal{I}_x[V]$: at every grid node $y_i$,
$\mathcal{I}_x[V](y_i) = y_i V(x, y_i)$. -/
@[grind =]
theorem ncvarInterpSlice_pt {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) (i : Fin (N + 2)) :
    ncvarInterpSlice G V x (G.pt i) = G.pt i * V x (G.pt i) := by
  rw [ncvarInterpSlice_eq_piecewiseLinearInterp_mul, piecewiseLinearInterp_pt]

/-- Vanishing of $\mathcal{I}_x[V]$ at the origin: $\mathcal{I}_x[V](0) = 0$. -/
@[grind =]
theorem ncvarInterpSlice_zero {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) :
    ncvarInterpSlice G V x 0 = 0 := by
  simpa [G.pt_zero] using ncvarInterpSlice_pt G V x 0

/-- Vanishing of $\mathcal{I}_x[V]$ for nonpositive arguments $u \le 0$. -/
theorem ncvarInterpSlice_of_nonpos {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) {u : ℝ} (hu : u ≤ 0) :
    ncvarInterpSlice G V x u = 0 := by
  rw [ncvarInterpSlice_eq_piecewiseLinearInterp_mul, piecewiseLinearInterp_of_nonpos G _ hu,
    zero_mul]

/-- Pointwise monotonicity of $\mathcal{I}_x[V]$ with respect to $V$ on $(0, B]$. -/
theorem ncvarInterpSlice_mono {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} (hV : ∀ y ∈ Set.Ioc 0 B, V₁ x y ≤ V₂ x y) (u : ℝ) :
    ncvarInterpSlice G V₁ x u ≤ ncvarInterpSlice G V₂ x u := by
  rw [ncvarInterpSlice_eq_piecewiseLinearInterp_mul,
    ncvarInterpSlice_eq_piecewiseLinearInterp_mul]
  refine piecewiseLinearInterp_mono G (fun i ↦ ?_) u
  cases i using Fin.cases with
  | zero => simp [G.pt_zero]
  | succ k =>
    have hpos : 0 < G.pt k.succ := G.pos_of_ne_zero (Fin.succ_ne_zero k)
    exact mul_le_mul_of_nonneg_left (hV (G.pt k.succ) ⟨hpos, G.pt_le k.succ⟩) hpos.le

/-- **Linearity of $\mathcal{I}_x[V]$ under constant shifts**: for $u \in [0, B]$,
$\mathcal{I}_x[V + c](u) = \mathcal{I}_x[V](u) + c u$. -/
theorem ncvarInterpSlice_add_const {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (c : ℝ) (x : S) {u : ℝ} (hu : u ∈ Set.Icc 0 B) :
    ncvarInterpSlice G (fun x' y' ↦ V x' y' + c) x u =
      ncvarInterpSlice G V x u + c * u := by
  rw [ncvarInterpSlice_eq_piecewiseLinearInterp_mul,
    ncvarInterpSlice_eq_piecewiseLinearInterp_mul]
  have hfun : (fun y : ℝ ↦ y * (V x y + c)) = (fun y ↦ y * V x y) + (fun y ↦ c * y) := by
    ext y; dsimp; ring
  rw [hfun, piecewiseLinearInterp_add, piecewiseLinearInterp_linear G c hu]

/-- **Linear-weight difference bound for $\mathcal{I}_x[V]$** (via nodal error propagation): if
$|V_1(x, G.\mathrm{pt}(i+1)) - V_2(x, G.\mathrm{pt}(i+1))| \le D$ at every positive grid node, then
$|\mathcal{I}_x[V_1](u) - \mathcal{I}_x[V_2](u)| \le D u$ for all $u \in [0, B]$. -/
theorem abs_ncvarInterpSlice_sub_le_mul_of_grid {S : Type*} {N : ℕ} {B : ℝ}
    (G : SortedGrid N B) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ} {x : S}
    (hV : ∀ i : Fin (N + 1), |V₁ x (G.pt i.succ) - V₂ x (G.pt i.succ)| ≤ D)
    {u : ℝ} (hu : u ∈ Set.Icc 0 B) :
    |ncvarInterpSlice G V₁ x u - ncvarInterpSlice G V₂ x u| ≤ D * u := by
  rw [ncvarInterpSlice_eq_piecewiseLinearInterp_mul,
    ncvarInterpSlice_eq_piecewiseLinearInterp_mul, mul_comm D u]
  refine abs_piecewiseLinearInterp_sub_le_weighted G (by ring) (by ring) (fun i ↦ ?_) hu
  have hpos : 0 < G.pt i.succ := G.pos_of_ne_zero (Fin.succ_ne_zero i)
  rw [← mul_sub, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (hV i) hpos.le

/-- **Weighted difference bound for $\mathcal{I}_x[V]$**: if $|V_1(x, y) - V_2(x, y)| \le D$ for all
$y \in (0, B]$, then $|\mathcal{I}_x[V_1](u) - \mathcal{I}_x[V_2](u)| \le D u$ for all
$u \in [0, B]$. -/
theorem abs_ncvarInterpSlice_sub_le_mul {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {V₁ V₂ : S → ℝ → ℝ} {D : ℝ} {x : S}
    (hV : ∀ y ∈ Set.Ioc 0 B, |V₁ x y - V₂ x y| ≤ D)
    {u : ℝ} (hu : u ∈ Set.Icc 0 B) :
    |ncvarInterpSlice G V₁ x u - ncvarInterpSlice G V₂ x u| ≤ D * u :=
  abs_ncvarInterpSlice_sub_le_mul_of_grid G
    (fun i ↦ hV (G.pt i.succ) ⟨G.pos_of_ne_zero (Fin.succ_ne_zero i), G.pt_le i.succ⟩) hu

/-- **Concavity preservation of $\mathcal{I}_x[V]$**: if the perspective function
$y \mapsto \mathbf{1}_{y \ne 0} y V(x, y)$ is concave on $[0, B]$, then
$u \mapsto \mathcal{I}_x[V](u)$ is concave on $[0, B]$. -/
theorem concaveOn_ncvarInterpSlice {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {V : S → ℝ → ℝ} {x : S}
    (hV : ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V x y)) :
    ConcaveOn ℝ (Set.Icc 0 B) (ncvarInterpSlice G V x) := by
  have heq : ncvarInterpSlice G V x =
      piecewiseLinearInterp G (fun y ↦ if y = 0 then 0 else y * V x y) := by
    ext u; exact ncvarInterpSlice_apply G V x u
  rw [heq]; exact concaveOn_piecewiseLinearInterp G hV

/-- Under Assumption 2 (`IsNCVaRInitValue B V`), $\mathcal{I}_x[V]$ is concave on $[0, B]$ for
every state $x \in S$. -/
theorem IsNCVaRInitValue.concaveOn_ncvarInterpSlice {S : Type*} {N : ℕ} {B : ℝ}
    (G : SortedGrid N B) {V : S → ℝ → ℝ} (hV : IsNCVaRInitValue B V) (x : S) :
    ConcaveOn ℝ (Set.Icc 0 B) (ncvarInterpSlice G V x) :=
  Papers.arxiv_2405_01718.concaveOn_ncvarInterpSlice G (hV.concaveOn x)

/-- **$2 L \cdot G.\mathrm{mesh}$ Lipschitz approximation bound for $\mathcal{I}_x[V]$**: if the
perspective slice $u \mapsto \mathbf{1}_{u \ne 0} u V(x, u)$ is $L$-Lipschitz on $[0, B]$ with
$L \ge 0$, then
$|\mathcal{I}_x[V](u) - \mathbf{1}_{u \ne 0} u V(x, u)| \le 2 L \cdot G.\mathrm{mesh}$
for all $u \in [0, B]$. -/
theorem abs_ncvarInterpSlice_sub_self_le {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {V : S → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) {x : S}
    (hLip : ∀ u₁ ∈ Set.Icc 0 B, ∀ u₂ ∈ Set.Icc 0 B,
      |(if u₁ = 0 then 0 else u₁ * V x u₁) - (if u₂ = 0 then 0 else u₂ * V x u₂)| ≤
        L * |u₁ - u₂|)
    {u : ℝ} (hu : u ∈ Set.Icc 0 B) :
    |ncvarInterpSlice G V x u - (if u = 0 then 0 else u * V x u)| ≤ 2 * L * G.mesh := by
  rw [ncvarInterpSlice_apply]
  exact abs_piecewiseLinearInterp_sub_self_le G hL hLip hu

end PerspectiveLinearInterp

/-! ### 2. Rescaling Identities and Properties P1–P2 of $\mathbf{T}_{\mathcal{I}}$ -/

section InterpolatedBellmanSliceAndP1P2

/-- Uniform bound on `|piecewiseLinearInterp G f u|` by the maximum node value. -/
lemma abs_piecewiseLinearInterp_le_sup {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f : ℝ → ℝ) (u : ℝ) :
    |piecewiseLinearInterp G f u| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 2) ↦ |f (G.pt k)|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 2) ↦ |f (G.pt k)|)
  have hle : ∀ k : Fin (N + 2), |f (G.pt k)| ≤ M := fun k ↦
    Finset.le_sup' (fun j : Fin (N + 2) ↦ |f (G.pt j)|) (Finset.mem_univ k)
  by_cases hu : u ∈ Set.Icc 0 B
  · obtain ⟨i, hui⟩ := G.exists_cell hu
    rw [piecewiseLinearInterp_eq_cell G f hui]
    have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hpos : 0 < G.pt i.succ - G.pt i.castSucc := sub_pos.mpr (G.strictMono hlt)
    set t : ℝ := (u - G.pt i.castSucc) / (G.pt i.succ - G.pt i.castSucc)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hui.1) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hui.2 _)
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : f (G.pt i.castSucc) +
        ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
          (u - G.pt i.castSucc) =
        (1 - t) * f (G.pt i.castSucc) + t * f (G.pt i.succ) := by
      simp only [t]; field_simp; ring
    rw [hcomb]
    calc |(1 - t) * f (G.pt i.castSucc) + t * f (G.pt i.succ)|
        ≤ |(1 - t) * f (G.pt i.castSucc)| + |t * f (G.pt i.succ)| := abs_add_le _ _
      _ = (1 - t) * |f (G.pt i.castSucc)| + t * |f (G.pt i.succ)| := by
          rw [abs_mul, abs_of_nonneg h1t0, abs_mul, abs_of_nonneg ht0]
      _ ≤ (1 - t) * M + t * M := add_le_add
          (mul_le_mul_of_nonneg_left (hle i.castSucc) h1t0)
          (mul_le_mul_of_nonneg_left (hle i.succ) ht0)
      _ = M := by ring
  · rcases lt_or_ge u 0 with hu0 | hu0
    · rw [piecewiseLinearInterp_of_lt_zero G f hu0, ← G.pt_zero]
      exact hle 0
    · have huB : B < u := lt_of_not_ge fun hleB ↦ hu ⟨hu0, hleB⟩
      rw [piecewiseLinearInterp_of_gt G f huB, ← G.pt_last]
      exact hle ⟨N + 1, Nat.lt_succ_self _⟩

/-- Upper boundedness of the image inside `interpNCVaRBellmanActionVal`. -/
lemma bddAbove_interpNCVaRBellman_image {S : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (V : S → ℝ → ℝ) (y κxa : ℝ) (p : S → ℝ) :
    BddAbove ((fun ξ : S → ℝ ↦
      ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x') ''
        ncvarXiSet y κxa p) := by
  let M : S → ℝ := fun x' ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N x' + 2) ↦
        |(if (G x').pt k = 0 then 0 else (G x').pt k * V x' ((G x').pt k))|)
  refine ⟨∑ x' : S, (M x' / |y|) * |p x'|, ?_⟩
  rintro _ ⟨ξ, _, rfl⟩
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  calc (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x'
      ≤ |(ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x'| := le_abs_self _
    _ = (|ncvarInterpSlice (G x') V x' (y * ξ x')| / |y|) * |p x'| := by rw [abs_mul, abs_div]
    _ = (|piecewiseLinearInterp (G x') (fun u ↦ if u = 0 then 0 else u * V x' u) (y * ξ x')| /
          |y|) * |p x'| := by rw [ncvarInterpSlice_apply]
    _ ≤ (M x' / |y|) * |p x'| :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (abs_piecewiseLinearInterp_le_sup (G x') _ _) (abs_nonneg y))
          (abs_nonneg _)

/-- Uniform supremum difference bound on nonempty bounded-above images. -/
lemma abs_sSup_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → ℝ} (hf : BddAbove (f '' s)) (hg : BddAbove (g '' s))
    {D : ℝ} (hfg : ∀ x ∈ s, |f x - g x| ≤ D) :
    |sSup (f '' s) - sSup (g '' s)| ≤ D := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (csSup_le (hs.image f) ?_),
    sub_le_iff_le_add'.mpr (csSup_le (hs.image g) ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : f x ≤ g x + D := by linarith [(abs_sub_le_iff.mp (hfg x hx)).1]
    exact h1.trans (add_le_add (le_csSup hg ⟨x, hx, rfl⟩) le_rfl)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : g x ≤ f x + D := by linarith [(abs_sub_le_iff.mp (hfg x hx)).2]
    exact h1.trans (add_le_add (le_csSup hf ⟨x, hx, rfl⟩) le_rfl)

/-- Uniform finite-infimum difference bound over a nonempty `Finset`. -/
lemma abs_finset_inf'_sub_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {D : ℝ} (hfg : ∀ a ∈ s, |f a - g a| ≤ D) :
    |s.inf' hs f - s.inf' hs g| ≤ D := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
  · rw [← sub_le_iff_le_add]
    refine Finset.le_inf' hs _ fun a ha ↦ ?_
    have h1 : f a - D ≤ g a := by linarith [(abs_sub_le_iff.mp (hfg a ha)).1]
    exact (sub_le_sub_right (Finset.inf'_le f ha) D).trans h1
  · rw [← sub_le_iff_le_add]
    refine Finset.le_inf' hs _ fun a ha ↦ ?_
    have h1 : g a - D ≤ f a := by linarith [(abs_sub_le_iff.mp (hfg a ha)).2]
    exact (sub_le_sub_right (Finset.inf'_le g ha) D).trans h1

private lemma finset_inf'_add_const_local {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (d : ℝ) :
    s.inf' hs (fun a ↦ f a + d) = s.inf' hs f + d := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    exact (Finset.inf'_le (fun a' ↦ f a' + d) ha).trans_eq (by linarith)
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun a' ↦ f a' + d)
    exact (add_le_add (Finset.inf'_le f ha) le_rfl).trans_eq (by linarith)

/-- **Rescaling identity for `normInterpNCVaRBellmanActionVal`**: the normalized-confidence
interpolated action-value operator at confidence level $y$ and budget $\kappa$ equals the
unnormalized interpolated action-value operator with unit budget $\kappa \equiv 1$ at rescaled
confidence level $y / \kappa(x, a)$. -/
theorem normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal {S A : Type*} [Fintype S]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    normInterpNCVaRBellmanActionVal G P C κ γ V x y a =
      interpNCVaRBellmanActionVal G P C (fun _ _ ↦ 1) γ V x (y / κ x a) a := by
  rw [normInterpNCVaRBellmanActionVal_apply, interpNCVaRBellmanActionVal_apply]
  have hset : ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal) =
      ncvarXiSet (y / κ x a) 1 (fun x' ↦ (P x a x').toReal) := by
    ext ξ; simp [ncvarXiSet_def]
  have hfun : (fun ξ : S → ℝ ↦
      ∑ x' : S, ((κ x a / y) * ncvarInterpSlice (G x') V x' (y * ξ x' / κ x a)) *
        (P x a x').toReal) =
      (fun ξ : S → ℝ ↦
        ∑ x' : S, (ncvarInterpSlice (G x') V x' ((y / κ x a) * ξ x') / (y / κ x a)) *
          (P x a x').toReal) := by
    ext ξ; refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [div_mul_eq_mul_div y (κ x a) (ξ x'), div_div_eq_mul_div]; ring
  rw [hset, hfun]

/-- **Rescaling identity for `normNCVaRBellmanActionVal`**: the exact normalized-confidence
action-value operator at confidence level $y$ and budget $\kappa$ equals the unnormalized exact
action-value operator with unit budget $\kappa \equiv 1$ at rescaled confidence level
$y / \kappa(x, a)$. -/
theorem normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    normNCVaRBellmanActionVal P C κ γ V x y a =
      ncvarBellmanActionVal P C (fun _ _ ↦ 1) γ V x (y / κ x a) a := by
  rw [normNCVaRBellmanActionVal_apply, ncvarBellmanActionVal_apply]
  have hset : ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal) =
      ncvarXiSet (y / κ x a) 1 (fun x' ↦ (P x a x').toReal) := by
    ext ξ; simp [ncvarXiSet_def]
  have hfun : (fun ξ : S → ℝ ↦
      ∑ x' : S, ξ x' * V x' (y * ξ x' / κ x a) * (P x a x').toReal) =
      (fun ξ : S → ℝ ↦
        ∑ x' : S, ξ x' * V x' ((y / κ x a) * ξ x') * (P x a x').toReal) := by
    ext ξ; refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [div_mul_eq_mul_div]
  rw [hset, hfun]

/-- **Property P1 (Monotonicity) for `interpNCVaRBellmanActionVal`**: if $0 \le \gamma$,
$0 < y \le \kappa(x, a)$, and $V_1 \le V_2$, then
`interpNCVaRBellmanActionVal G P C κ γ V₁ x y a ≤ interpNCVaRBellmanActionVal G P C κ γ V₂ x y a`.
-/
theorem interpNCVaRBellmanActionVal_mono {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} (hV : V₁ ≤ V₂)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) :
    interpNCVaRBellmanActionVal G P C κ γ V₁ x y a ≤
      interpNCVaRBellmanActionVal G P C κ γ V₂ x y a := by
  rw [interpNCVaRBellmanActionVal_apply, interpNCVaRBellmanActionVal_apply]
  have hne : (ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)).Nonempty :=
    (nonempty_ncvarXiSet_iff hy (P x a).isProbDist_toProbDist).mpr hyκ
  have hbdd₂ := bddAbove_interpNCVaRBellman_image G V₂ y (κ x a) (fun x' ↦ (P x a x').toReal)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (csSup_le (hne.image _) ?_) hγ)
  rintro _ ⟨ξ, hξ, rfl⟩
  refine (Finset.sum_le_sum fun x' _ ↦ ?_).trans (le_csSup hbdd₂ ⟨ξ, hξ, rfl⟩)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (ncvarInterpSlice_mono (G x') (fun y' _ ↦ hV x' y') (y * ξ x')) hy.le)
    ENNReal.toReal_nonneg

/-- **Property P1 (Monotonicity) for `interpNCVaRBellmanOp`**: if $0 \le \gamma$, $0 < y$,
$\forall a, y \le \kappa(x, a)$, and $V_1 \le V_2$, then
`interpNCVaRBellmanOp G P C κ γ V₁ x y ≤ interpNCVaRBellmanOp G P C κ γ V₂ x y`. -/
theorem interpNCVaRBellmanOp_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} (hV : V₁ ≤ V₂)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) :
    interpNCVaRBellmanOp G P C κ γ V₁ x y ≤ interpNCVaRBellmanOp G P C κ γ V₂ x y := by
  rw [interpNCVaRBellmanOp_apply, interpNCVaRBellmanOp_apply]
  refine Finset.le_inf' Finset.univ_nonempty _ fun a ha ↦
    (Finset.inf'_le _ ha).trans (interpNCVaRBellmanActionVal_mono G P C κ hγ hV x hy a (hyκ a))

/-- **Property P1 (Monotonicity) for `normInterpNCVaRBellmanActionVal`**: if $0 \le \gamma$,
$0 < y \le \kappa(x, a)$, and $V_1 \le V_2$, then
`normInterpNCVaRBellmanActionVal G P C κ γ V₁ x y a ≤
  normInterpNCVaRBellmanActionVal G P C κ γ V₂ x y a`. -/
theorem normInterpNCVaRBellmanActionVal_mono {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} (hV : V₁ ≤ V₂)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) :
    normInterpNCVaRBellmanActionVal G P C κ γ V₁ x y a ≤
      normInterpNCVaRBellmanActionVal G P C κ γ V₂ x y a := by
  have hκ : 0 < κ x a := hy.trans_le hyκ
  rw [normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
    normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal]
  exact interpNCVaRBellmanActionVal_mono G P C (fun _ _ ↦ 1) hγ hV x
    (div_pos hy hκ) a ((div_le_one hκ).mpr hyκ)

/-- **Property P1 (Monotonicity) for `normInterpNCVaRBellmanOp`**: if $0 \le \gamma$, $0 < y$,
$\forall a, y \le \kappa(x, a)$, and $V_1 \le V_2$, then
`normInterpNCVaRBellmanOp G P C κ γ V₁ x y ≤ normInterpNCVaRBellmanOp G P C κ γ V₂ x y`. -/
theorem normInterpNCVaRBellmanOp_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} (hV : V₁ ≤ V₂)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) :
    normInterpNCVaRBellmanOp G P C κ γ V₁ x y ≤
      normInterpNCVaRBellmanOp G P C κ γ V₂ x y := by
  rw [normInterpNCVaRBellmanOp_apply, normInterpNCVaRBellmanOp_apply]
  refine Finset.le_inf' Finset.univ_nonempty _ fun a ha ↦
    (Finset.inf'_le _ ha).trans (normInterpNCVaRBellmanActionVal_mono G P C κ hγ hV x hy a (hyκ a))

/-- **Property P2 (Translation Invariance) for `interpNCVaRBellmanActionVal`**: for $c \in
\mathbb{R}$ and $0 < y \le \kappa(x, a) \le B$, shifting $V$ by $c$ shifts
`interpNCVaRBellmanActionVal` by $\gamma c$. -/
theorem interpNCVaRBellmanActionVal_add_const {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    (γ : ℝ) (V : S → ℝ → ℝ) (c : ℝ) (x : S) {y : ℝ} (hy : 0 < y) (a : A)
    (hyκ : y ≤ κ x a) (hκB : κ x a ≤ B) :
    interpNCVaRBellmanActionVal G P C κ γ (fun x' y' ↦ V x' y' + c) x y a =
      interpNCVaRBellmanActionVal G P C κ γ V x y a + γ * c := by
  rw [interpNCVaRBellmanActionVal_apply, interpNCVaRBellmanActionVal_apply]
  set s := ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)
  set f : (S → ℝ) → ℝ := fun ξ ↦
    ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * (P x a x').toReal
  set fc : (S → ℝ) → ℝ := fun ξ ↦
    ∑ x' : S, (ncvarInterpSlice (G x') (fun x' y' ↦ V x' y' + c) x' (y * ξ x') / y) *
      (P x a x').toReal
  have hs : s.Nonempty := (nonempty_ncvarXiSet_iff hy (P x a).isProbDist_toProbDist).mpr hyκ
  have hbdd_f : BddAbove (f '' s) :=
    bddAbove_interpNCVaRBellman_image G V y (κ x a) (fun x' ↦ (P x a x').toReal)
  have hbdd_fc : BddAbove (fc '' s) :=
    bddAbove_interpNCVaRBellman_image G (fun x' y' ↦ V x' y' + c) y (κ x a)
      (fun x' ↦ (P x a x').toReal)
  have hshift : ∀ ξ ∈ s, fc ξ = f ξ + c := fun ξ hξ ↦ by
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    have hterm : ∀ x' : S,
        (ncvarInterpSlice (G x') (fun x' y' ↦ V x' y' + c) x' (y * ξ x') / y) *
            (P x a x').toReal =
          (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * (P x a x').toReal +
            c * (ξ x' * (P x a x').toReal) := fun x' ↦ by
      have hu : y * ξ x' ∈ Set.Icc 0 B :=
        ⟨mul_nonneg hy.le (hξ'.1 x').1,
          ((mul_le_mul_of_nonneg_left (hξ'.1 x').2 hy.le).trans_eq
            (mul_div_cancel₀ (κ x a) hy.ne')).trans hκB⟩
      rw [ncvarInterpSlice_add_const (G x') V c x' hu, add_div, add_mul,
        mul_left_comm c y (ξ x'), mul_div_cancel_left₀ (c * ξ x') hy.ne', mul_assoc]
    simp only [fc, f, Finset.sum_congr rfl fun x' _ ↦ hterm x', Finset.sum_add_distrib,
      ← Finset.mul_sum, hξ'.2, mul_one]
  have hsup : sSup (fc '' s) = sSup (f '' s) + c := by
    refine le_antisymm (csSup_le (hs.image fc) ?_) ?_
    · rintro _ ⟨ξ, hξ, rfl⟩
      rw [hshift ξ hξ]
      exact add_le_add (le_csSup hbdd_f ⟨ξ, hξ, rfl⟩) le_rfl
    · have hle : sSup (f '' s) ≤ sSup (fc '' s) - c := by
        refine csSup_le (hs.image f) ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        rw [le_sub_iff_add_le, ← hshift ξ hξ]
        exact le_csSup hbdd_fc ⟨ξ, hξ, rfl⟩
      linarith
  rw [hsup]; ring

/-- **Property P2 (Translation Invariance) for `interpNCVaRBellmanOp`**: for $c \in \mathbb{R}$,
$0 < y$, and $\forall a, y \le \kappa(x, a) \le B$,
`interpNCVaRBellmanOp G P C κ γ (fun x' y' ↦ V x' y' + c) x y =
  interpNCVaRBellmanOp G P C κ γ V x y + γ * c`. -/
theorem interpNCVaRBellmanOp_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (c : ℝ) (x : S) {y : ℝ}
    (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) (hκB : ∀ a, κ x a ≤ B) :
    interpNCVaRBellmanOp G P C κ γ (fun x' y' ↦ V x' y' + c) x y =
      interpNCVaRBellmanOp G P C κ γ V x y + γ * c := by
  rw [interpNCVaRBellmanOp_apply, interpNCVaRBellmanOp_apply]
  have hfun : (fun a : A ↦ interpNCVaRBellmanActionVal G P C κ γ (fun x' y' ↦ V x' y' + c) x y a) =
      (fun a : A ↦ interpNCVaRBellmanActionVal G P C κ γ V x y a + γ * c) := by
    ext a; exact interpNCVaRBellmanActionVal_add_const G P C κ γ V c x hy a (hyκ a) (hκB a)
  rw [hfun, finset_inf'_add_const_local]

/-- **Property P2 (Translation Invariance) for `normInterpNCVaRBellmanActionVal`**: for a
state-dependent unit grid family `G : ∀ x', SortedGrid (N x') 1`, $c \in \mathbb{R}$, and
$0 < y \le \kappa(x, a)$, shifting $V$ by $c$ shifts `normInterpNCVaRBellmanActionVal` by
$\gamma c$. -/
theorem normInterpNCVaRBellmanActionVal_add_const {S A : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    (γ : ℝ) (V : S → ℝ → ℝ) (c : ℝ) (x : S) {y : ℝ} (hy : 0 < y) (a : A)
    (hyκ : y ≤ κ x a) :
    normInterpNCVaRBellmanActionVal G P C κ γ (fun x' y' ↦ V x' y' + c) x y a =
      normInterpNCVaRBellmanActionVal G P C κ γ V x y a + γ * c := by
  have hκ : 0 < κ x a := hy.trans_le hyκ
  rw [normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
    normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal]
  exact interpNCVaRBellmanActionVal_add_const G P C (fun _ _ ↦ 1) γ V c x
    (div_pos hy hκ) a ((div_le_one hκ).mpr hyκ) le_rfl

/-- **Property P2 (Translation Invariance) for `normInterpNCVaRBellmanOp`**: for a
state-dependent unit grid family `G : ∀ x', SortedGrid (N x') 1`, $c \in \mathbb{R}$, $0 < y$, and
$\forall a, y \le \kappa(x, a)$,
`normInterpNCVaRBellmanOp G P C κ γ (fun x' y' ↦ V x' y' + c) x y =
  normInterpNCVaRBellmanOp G P C κ γ V x y + γ * c`. -/
theorem normInterpNCVaRBellmanOp_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (c : ℝ) (x : S) {y : ℝ} (hy : 0 < y)
    (hyκ : ∀ a, y ≤ κ x a) :
    normInterpNCVaRBellmanOp G P C κ γ (fun x' y' ↦ V x' y' + c) x y =
      normInterpNCVaRBellmanOp G P C κ γ V x y + γ * c := by
  rw [normInterpNCVaRBellmanOp_apply, normInterpNCVaRBellmanOp_apply]
  have hfun :
      (fun a : A ↦ normInterpNCVaRBellmanActionVal G P C κ γ (fun x' y' ↦ V x' y' + c) x y a) =
        (fun a : A ↦ normInterpNCVaRBellmanActionVal G P C κ γ V x y a + γ * c) := by
    ext a; exact normInterpNCVaRBellmanActionVal_add_const G P C κ γ V c x hy a (hyκ a)
  rw [hfun, finset_inf'_add_const_local]

end InterpolatedBellmanSliceAndP1P2

end Papers.arxiv_2405_01718
