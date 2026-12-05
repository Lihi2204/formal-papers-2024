module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2403_16243.CornerSets
public import Papers.arxiv_2403_16243.HookFormula
public import Papers.arxiv_2403_16243.MacdonaldWeights
public import Papers.arxiv_2403_16243.ProbDefs
public import Papers.arxiv_2403_16243.SumToOne
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.SkewTableau
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching

/-!
# Local Probabilistic Bijections and Up/Down Operator Commutation Relations

This module formalizes:
- Local probabilistic bijections and the local weight identity between `𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ)`
  and `𝒰^k(λ, ρ)`.
- Finite sets of horizontal/vertical sub-strips and super-strips and rectangular diagrams.
- The `(q, t)`-up operator `U_x(q, t)` and `(q, t)`-dual down operator `D*_y(q, t)` on bivariate
  formal power series with coefficients in `YoungDiagram →₀ K`, proving Theorem 3.5
  (`D*_y(q, t) U_x(q, t) = (1 + xy) U_x(q, t) D*_y(q, t)`) and its Schur specializations
  Theorem 2.5 (`D*_y U_x = (1 + xy) U_x D*_y` and `(1 - xy) D_y U_x = U_x D_y`).

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open Finset

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDOps : DecidableEq YoungDiagram := decidableEqYD

/-! ### Local probabilistic bijection and local weight identity -/

section LocalProbBij

variable {K : Type*} [Field K]

/-- The local probabilistic bijection between `𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ)` (weighted by `ω`) and
`𝒰^k(λ, ρ)` (weighted by `ω̄`) for generic `(q, t)`. -/
def localProbBij {q t : K} (hqt : IsGenericQT q t) (lam rho : YoungDiagram) (k : ℕ) :
    ProbabilisticBijection
      (fun μ : {mu // mu ∈ DSetUnion lam rho k} ↦ omegaLocal q t lam rho μ.1)
      (fun ν : {nu // nu ∈ USet lam rho k} ↦ omegaBarLocal q t lam rho ν.1) where
  fwd μ ν := fwdProb q t lam rho μ.1 ν.1
  bwd μ ν := bwdProb q t lam rho μ.1 ν.1
  sum_fwd μ := by
    rw [Finset.sum_coe_sort (USet lam rho k) (fun nu ↦ fwdProb q t lam rho μ.1 nu)]
    exact sum_fwdProb_USet_eq_one hqt μ.2
  sum_bwd ν := by
    rw [Finset.sum_coe_sort (DSetUnion lam rho k) (fun mu ↦ bwdProb q t lam rho mu ν.1)]
    exact sum_bwdProb_DSetUnion_eq_one hqt ν.2
  compat μ ν := omegaLocal_mul_fwdProb_eq_bwdProb_mul_omegaBarLocal hqt μ.2 ν.2

/-- Local weight identity (eq. (3.7) / (4.1)): under generic `(q, t)`,
`∑_{μ ∈ 𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ)} ω_{λ, ρ}(μ) = ∑_{ν ∈ 𝒰^k(λ, ρ)} ω̄_{λ, ρ}(ν)`. -/
theorem sum_omegaLocal_eq_sum_omegaBarLocal {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (k : ℕ) :
    ∑ mu ∈ DSetUnion lam rho k, omegaLocal q t lam rho mu =
      ∑ nu ∈ USet lam rho k, omegaBarLocal q t lam rho nu := by
  have h := (localProbBij hqt lam rho k).sum_weight_eq
  rw [Finset.sum_coe_sort (DSetUnion lam rho k) (fun mu ↦ omegaLocal q t lam rho mu),
    Finset.sum_coe_sort (USet lam rho k) (fun nu ↦ omegaBarLocal q t lam rho nu)] at h
  exact h

end LocalProbBij

/-! ### Finite sets of horizontal and vertical strips -/

section StripSets

/-- All Young diagrams `μ ≤ λ`. -/
noncomputable def subDiagrams (lam : YoungDiagram) : Finset YoungDiagram := by
  classical
  exact (lam.cells.powerset.filter fun s : Finset (ℕ × ℕ) ↦
    IsLowerSet (s : Set (ℕ × ℕ))).attach.image fun s ↦
      ⟨s.1, (Finset.mem_filter (p := fun t : Finset (ℕ × ℕ) ↦
        IsLowerSet (t : Set (ℕ × ℕ))).mp s.2).2⟩

/-- Membership in `subDiagrams`: `μ ∈ subDiagrams λ ↔ μ ≤ λ`. -/
@[simp]
theorem mem_subDiagrams {lam mu : YoungDiagram} :
    mu ∈ subDiagrams lam ↔ mu ≤ lam := by
  classical
  simp only [subDiagrams, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩ c hc
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hc
  · intro hle
    exact ⟨mu.cells, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (YoungDiagram.cells_subset_iff.mpr hle), mu.isLowerSet⟩, rfl⟩

/-- All diagrams `μ` obtained from `λ` by removing a horizontal strip of size `r`. -/
noncomputable def horizSubStrips (lam : YoungDiagram) (r : ℕ) : Finset YoungDiagram := by
  classical
  exact (subDiagrams lam).filter fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = r

/-- All diagrams `μ` obtained from `λ` by removing a vertical strip of size `r`. -/
noncomputable def vertSubStrips (lam : YoungDiagram) (r : ℕ) : Finset YoungDiagram := by
  classical
  exact (subDiagrams lam).filter fun mu ↦ lam.IsVerticalStrip mu ∧ lam.card - mu.card = r

/-- Membership characterization for `horizSubStrips`. -/
@[simp]
theorem mem_horizSubStrips {lam mu : YoungDiagram} {r : ℕ} :
    mu ∈ horizSubStrips lam r ↔ lam.InterlacedBy mu ∧ lam.card - mu.card = r := by
  classical
  simp only [horizSubStrips, Finset.mem_filter, mem_subDiagrams, and_iff_right_iff_imp]
  exact fun h ↦ h.1.le

/-- Membership characterization for `vertSubStrips`. -/
@[simp]
theorem mem_vertSubStrips {lam mu : YoungDiagram} {r : ℕ} :
    mu ∈ vertSubStrips lam r ↔ lam.IsVerticalStrip mu ∧ lam.card - mu.card = r := by
  classical
  simp only [vertSubStrips, Finset.mem_filter, mem_subDiagrams, and_iff_right_iff_imp]
  exact fun h ↦ h.1.le

/-- The rectangular Young diagram of height `m` (rows `0, …, m - 1`) and width `n`
(columns `0, …, n - 1`). -/
def rectDiagram (m n : ℕ) : YoungDiagram where
  cells := Finset.range m ×ˢ Finset.range n
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨lt_of_le_of_lt hi h.1, lt_of_le_of_lt hj h.2⟩

/-- Membership in `rectDiagram m n`. -/
@[simp]
theorem mem_rectDiagram {m n : ℕ} {c : ℕ × ℕ} :
    c ∈ rectDiagram m n ↔ c.1 < m ∧ c.2 < n := by
  change c ∈ Finset.range m ×ˢ Finset.range n ↔ c.1 < m ∧ c.2 < n
  simp

/-- Containment in `rectDiagram m n` is equivalent to `colLen 0 ≤ m ∧ rowLen 0 ≤ n`. -/
theorem le_rectDiagram_iff {lam : YoungDiagram} {m n : ℕ} :
    lam ≤ rectDiagram m n ↔ lam.colLen 0 ≤ m ∧ lam.rowLen 0 ≤ n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hmem : (m, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hlt
      have := (mem_rectDiagram.mp (h hmem)).1
      omega
    · by_contra hlt
      push Not at hlt
      have hmem : (0, n) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      have := (mem_rectDiagram.mp (h hmem)).2
      omega
  · rintro ⟨hm, hn⟩ ⟨i, j⟩ hmem
    rw [mem_rectDiagram]
    have hi : i < lam.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le j) hmem)
    have hj : j < lam.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (lam.up_left_mem (Nat.zero_le i) le_rfl hmem)
    exact ⟨lt_of_lt_of_le hi hm, lt_of_lt_of_le hj hn⟩

/-- Transposition swaps height and width of `rectDiagram`. -/
@[simp]
theorem rectDiagram_transpose (m n : ℕ) : (rectDiagram m n).transpose = rectDiagram n m := by
  ext ⟨i, j⟩
  simp [and_comm]

/-- All diagrams `ν` obtained from `λ` by adding a horizontal strip of size `r`. -/
noncomputable def horizSuperStrips (lam : YoungDiagram) (r : ℕ) : Finset YoungDiagram := by
  classical
  exact (subDiagrams (rectDiagram (lam.colLen 0 + 1) (lam.rowLen 0 + r))).filter fun nu ↦
    nu.InterlacedBy lam ∧ nu.card - lam.card = r

/-- Membership characterization for `horizSuperStrips`. -/
@[simp]
theorem mem_horizSuperStrips {lam nu : YoungDiagram} {r : ℕ} :
    nu ∈ horizSuperStrips lam r ↔ nu.InterlacedBy lam ∧ nu.card - lam.card = r := by
  classical
  simp only [horizSuperStrips, Finset.mem_filter, mem_subDiagrams, and_iff_right_iff_imp]
  rintro ⟨hint, hcard⟩
  rw [le_rectDiagram_iff]
  constructor
  · by_contra hlt
    push Not at hlt
    have hmem : (lam.colLen 0 + 1, 0) ∈ nu := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hmem' : (lam.colLen 0, 0) ∈ lam := hint.mem_of_lt (Nat.lt_succ_self _) hmem
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem'
    omega
  · have hsub : lam.cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hint.le
    have hrow : nu.rowLen 0 - lam.rowLen 0 ≤ nu.card - lam.card := by
      have h1 : (nu.cells \ lam.cells).card = nu.card - lam.card :=
        Finset.card_sdiff_of_subset hsub
      rw [← h1]
      have hinj : (Finset.Ico (lam.rowLen 0) (nu.rowLen 0)).image (fun j ↦ (0, j)) ⊆
          nu.cells \ lam.cells := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
        refine Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj2, ?_⟩
        intro hmem
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        omega
      calc nu.rowLen 0 - lam.rowLen 0
          = (Finset.Ico (lam.rowLen 0) (nu.rowLen 0)).card := (Nat.card_Ico _ _).symm
        _ = ((Finset.Ico (lam.rowLen 0) (nu.rowLen 0)).image (fun j ↦ (0, j))).card :=
            (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
        _ ≤ (nu.cells \ lam.cells).card := Finset.card_le_card hinj
    omega

/-- All diagrams `ν` obtained from `λ` by adding a vertical strip of size `r`. -/
noncomputable def vertSuperStrips (lam : YoungDiagram) (r : ℕ) : Finset YoungDiagram :=
  (horizSuperStrips lam.transpose r).image YoungDiagram.transpose

/-- Membership characterization for `vertSuperStrips`. -/
@[simp]
theorem mem_vertSuperStrips {lam nu : YoungDiagram} {r : ℕ} :
    nu ∈ vertSuperStrips lam r ↔ nu.IsVerticalStrip lam ∧ nu.card - lam.card = r := by
  simp only [vertSuperStrips, Finset.mem_image, mem_horizSuperStrips]
  constructor
  · rintro ⟨nu', ⟨hint, hcard⟩, rfl⟩
    rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, YoungDiagram.transpose_transpose]
    exact ⟨hint, by simpa only [YoungDiagram.card_transpose] using hcard⟩
  · rintro ⟨hvert, hcard⟩
    refine ⟨nu.transpose, ⟨?_, by simpa only [YoungDiagram.card_transpose] using hcard⟩,
      YoungDiagram.transpose_transpose nu⟩
    exact YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvert

end StripSets

/-! ### Bivariate formal power series `K Y⟦x, y⟧` and up/down operators -/

section UpDownOperators

/-- The `K`-vector space `K Y⟦x, y⟧` of formal power series in two indeterminates `x` and `y` with
coefficients in the free `K`-module `YoungDiagram →₀ K`. -/
abbrev YDSeries2 (K : Type*) [Semiring K] : Type _ :=
  ℕ → ℕ → (YoungDiagram →₀ K)

/-- Basis element `λ` embedded as a constant series in `YDSeries2 K`. -/
noncomputable def ydBasis {K : Type*} [Semiring K] (lam : YoungDiagram) : YDSeries2 K :=
  fun a b ↦ if a = 0 ∧ b = 0 then Finsupp.single lam 1 else 0

/-- Coefficient of `x^a y^b` at partition `λ` in `f : YDSeries2 K`. -/
noncomputable def ydCoeff {K : Type*} [Semiring K] (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) : K :=
  f a b lam

/-- Two elements of `YDSeries2 K` are equal iff all their `(a, b, λ)` coefficients agree. -/
theorem ydSeries2_ext {K : Type*} [Semiring K] {f g : YDSeries2 K}
    (h : ∀ a b lam, ydCoeff a b lam f = ydCoeff a b lam g) : f = g := by
  funext a b; ext lam; exact h a b lam

/-- Multiplication of `f ∈ YDSeries2 K` by `x^p y^q` (monomial shift). -/
noncomputable def shiftXY {K : Type*} [Semiring K] (p q : ℕ) :
    YDSeries2 K →ₗ[K] YDSeries2 K where
  toFun f a b := if p ≤ a ∧ q ≤ b then f (a - p) (b - q) else 0
  map_add' f g := by
    funext a b; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by
    funext a b; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Coefficient formula for `shiftXY`. -/
@[simp]
theorem ydCoeff_shiftXY {K : Type*} [Semiring K] (p q a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (shiftXY p q f) =
      if p ≤ a ∧ q ≤ b then ydCoeff (a - p) (b - q) lam f else 0 := by
  change (if p ≤ a ∧ q ≤ b then f (a - p) (b - q) else 0) lam = _
  split_ifs <;> simp [ydCoeff]

/-- Multiplication by `1 + x y` on `YDSeries2 K`. -/
noncomputable def mulOneAddXY {K : Type*} [Semiring K] : YDSeries2 K →ₗ[K] YDSeries2 K :=
  LinearMap.id + shiftXY 1 1

/-- Multiplication by `1 - x y` on `YDSeries2 K`. -/
noncomputable def mulOneSubXY {K : Type*} [Ring K] : YDSeries2 K →ₗ[K] YDSeries2 K :=
  LinearMap.id - shiftXY 1 1

/-- Coefficient formula for `mulOneAddXY`. -/
@[simp]
theorem ydCoeff_mulOneAddXY {K : Type*} [Semiring K] (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (mulOneAddXY f) =
      ydCoeff a b lam f + if 1 ≤ a ∧ 1 ≤ b then ydCoeff (a - 1) (b - 1) lam f else 0 := by
  change (f a b + (shiftXY 1 1 f) a b) lam = _
  rw [Finsupp.add_apply]
  exact congrArg (ydCoeff a b lam f + ·) (ydCoeff_shiftXY 1 1 a b lam f)

/-- Coefficient formula for `mulOneSubXY`. -/
@[simp]
theorem ydCoeff_mulOneSubXY {K : Type*} [Ring K] (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (mulOneSubXY f) =
      ydCoeff a b lam f - if 1 ≤ a ∧ 1 ≤ b then ydCoeff (a - 1) (b - 1) lam f else 0 := by
  change (f a b - (shiftXY 1 1 f) a b) lam = _
  rw [Finsupp.sub_apply]
  exact congrArg (ydCoeff a b lam f - ·) (ydCoeff_shiftXY 1 1 a b lam f)

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → β →₀ M) (b : β) :
    (∑ a ∈ s, g a) b = ∑ a ∈ s, g a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem finsupp_sum_finset_sum {α β M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (s : Finset α) (g : α → β →₀ M) (h : β → M → N)
    (h0 : ∀ b, h b 0 = 0) (hadd : ∀ b x y, h b (x + y) = h b x + h b y) :
    (∑ a ∈ s, g a).sum h = ∑ a ∈ s, (g a).sum h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert ha]

/-- Linear operator acting in the `x`-variable via a step family
`step : ℕ → YoungDiagram → (YoungDiagram →₀ K)`. -/
noncomputable def seriesOpX {K : Type*} [Semiring K]
    (step : ℕ → YoungDiagram → (YoungDiagram →₀ K)) : YDSeries2 K →ₗ[K] YDSeries2 K where
  toFun f a b := ∑ p ∈ Finset.range (a + 1), (f (a - p) b).sum fun mu c ↦ c • step p mu
  map_add' f g := by
    funext a b
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finsupp.sum_add_index' (fun mu ↦ zero_smul K (step p mu))
      (fun mu x y ↦ add_smul x y (step p mu))
  map_smul' c f := by
    funext a b
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun mu ↦ zero_smul K (step p mu)), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun mu _ ↦ by simp only [smul_eq_mul, mul_smul]

/-- Linear operator acting in the `y`-variable via a step family
`step : ℕ → YoungDiagram → (YoungDiagram →₀ K)`. -/
noncomputable def seriesOpY {K : Type*} [Semiring K]
    (step : ℕ → YoungDiagram → (YoungDiagram →₀ K)) : YDSeries2 K →ₗ[K] YDSeries2 K where
  toFun f a b := ∑ r ∈ Finset.range (b + 1), (f a (b - r)).sum fun mu c ↦ c • step r mu
  map_add' f g := by
    funext a b
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Finsupp.sum_add_index' (fun mu ↦ zero_smul K (step r mu))
      (fun mu x y ↦ add_smul x y (step r mu))
  map_smul' c f := by
    funext a b
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun mu ↦ zero_smul K (step r mu)), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun mu _ ↦ by simp only [smul_eq_mul, mul_smul]

private theorem ydCoeff_seriesOpX {K : Type*} [Semiring K]
    (step : ℕ → YoungDiagram → (YoungDiagram →₀ K)) (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (seriesOpX step f) =
      ∑ p ∈ Finset.range (a + 1), (f (a - p) b).sum fun mu c ↦ c * step p mu lam := by
  change (∑ p ∈ Finset.range (a + 1), (f (a - p) b).sum fun mu c ↦ c • step p mu) lam = _
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.sum_apply]
  exact Finsupp.sum_congr fun mu _ ↦ by simp

private theorem ydCoeff_seriesOpY {K : Type*} [Semiring K]
    (step : ℕ → YoungDiagram → (YoungDiagram →₀ K)) (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (seriesOpY step f) =
      ∑ r ∈ Finset.range (b + 1), (f a (b - r)).sum fun mu c ↦ c * step r mu lam := by
  change (∑ r ∈ Finset.range (b + 1), (f a (b - r)).sum fun mu c ↦ c • step r mu) lam = _
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finsupp.sum_apply]
  exact Finsupp.sum_congr fun mu _ ↦ by simp

/-- Single-degree `(q, t)`-up step `λ ↦ ∑_{ν ≻ λ, |ν/λ| = r} ψ_{ν/λ}(q, t) ν`. -/
noncomputable def qtUpStep {K : Type*} [Field K] (q t : K) (r : ℕ) (lam : YoungDiagram) :
    YoungDiagram →₀ K :=
  ∑ nu ∈ horizSuperStrips lam r, Finsupp.single nu (psiSkew q t nu lam)

/-- Single-degree `(q, t)`-dual down step `λ ↦ ∑_{μ ≺' λ, |λ/μ| = r} φ*_{λ/μ}(q, t) μ`. -/
noncomputable def qtDualDownStep {K : Type*} [Field K] (q t : K) (r : ℕ) (lam : YoungDiagram) :
    YoungDiagram →₀ K :=
  ∑ mu ∈ vertSubStrips lam r, Finsupp.single mu (phiStarSkew q t lam mu)

/-- The `(q, t)`-up operator `U_x(q, t)` acting on `YDSeries2 K` (Section 3.2). -/
noncomputable def qtUpOp {K : Type*} [Field K] (q t : K) : YDSeries2 K →ₗ[K] YDSeries2 K :=
  seriesOpX (qtUpStep q t)

/-- The `(q, t)`-dual down operator `D*_y(q, t)` acting on `YDSeries2 K` (Section 3.2). -/
noncomputable def qtDualDownOp {K : Type*} [Field K] (q t : K) : YDSeries2 K →ₗ[K] YDSeries2 K :=
  seriesOpY (qtDualDownStep q t)

/-- Unweighted up step for Schur operators (`U_x λ = ∑_{ν ≻ λ} x^{|ν/λ|} ν`). -/
noncomputable def schurUpStep {K : Type*} [Semiring K] (r : ℕ) (lam : YoungDiagram) :
    YoungDiagram →₀ K :=
  ∑ nu ∈ horizSuperStrips lam r, Finsupp.single nu 1

/-- Unweighted down step for Schur operators (`D_y λ = ∑_{μ ≺ λ} y^{|λ/μ|} μ`). -/
noncomputable def schurDownStep {K : Type*} [Semiring K] (r : ℕ) (lam : YoungDiagram) :
    YoungDiagram →₀ K :=
  ∑ mu ∈ horizSubStrips lam r, Finsupp.single mu 1

/-- Unweighted dual down step for Schur operators (`D*_y λ = ∑_{μ ≺' λ} y^{|λ/μ|} μ`). -/
noncomputable def schurDualDownStep {K : Type*} [Semiring K] (r : ℕ) (lam : YoungDiagram) :
    YoungDiagram →₀ K :=
  ∑ mu ∈ vertSubStrips lam r, Finsupp.single mu 1

/-- The Schur up operator `U_x` (Section 2.2). -/
noncomputable def schurUpOp {K : Type*} [Semiring K] : YDSeries2 K →ₗ[K] YDSeries2 K :=
  seriesOpX schurUpStep

/-- The Schur down operator `D_y` (Section 2.2). -/
noncomputable def schurDownOp {K : Type*} [Semiring K] : YDSeries2 K →ₗ[K] YDSeries2 K :=
  seriesOpY schurDownStep

/-- The Schur dual down operator `D*_y` (Section 2.2). -/
noncomputable def schurDualDownOp {K : Type*} [Semiring K] : YDSeries2 K →ₗ[K] YDSeries2 K :=
  seriesOpY schurDualDownStep

private theorem qtUpStep_apply {K : Type*} [Field K] (q t : K) (r : ℕ) (rho nu : YoungDiagram) :
    qtUpStep q t r rho nu =
      if nu ∈ horizSuperStrips rho r then psiSkew q t nu rho else 0 := by
  rw [qtUpStep, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem qtDualDownStep_apply {K : Type*} [Field K] (q t : K) (r : ℕ)
    (nu lam : YoungDiagram) :
    qtDualDownStep q t r nu lam =
      if lam ∈ vertSubStrips nu r then phiStarSkew q t nu lam else 0 := by
  rw [qtDualDownStep, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem schurUpStep_apply {K : Type*} [Semiring K] (r : ℕ) (rho nu : YoungDiagram) :
    schurUpStep (K := K) r rho nu = if nu ∈ horizSuperStrips rho r then 1 else 0 := by
  rw [schurUpStep, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem schurDownStep_apply {K : Type*} [Semiring K] (r : ℕ) (nu lam : YoungDiagram) :
    schurDownStep (K := K) r nu lam = if lam ∈ horizSubStrips nu r then 1 else 0 := by
  rw [schurDownStep, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem schurDualDownStep_apply {K : Type*} [Semiring K] (r : ℕ) (nu lam : YoungDiagram) :
    schurDualDownStep (K := K) r nu lam = if lam ∈ vertSubStrips nu r then 1 else 0 := by
  rw [schurDualDownStep, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem qt_du_ud_step_eq {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (p r : ℕ) (rho lam : YoungDiagram) :
    (qtUpStep q t p rho).sum (fun nu c ↦ c * qtDualDownStep q t r nu lam) =
      (qtDualDownStep q t r rho).sum (fun mu c ↦ c * qtUpStep q t p mu lam) +
        if 1 ≤ p ∧ 1 ≤ r then
          (qtDualDownStep q t (r - 1) rho).sum (fun mu c ↦ c * qtUpStep q t (p - 1) mu lam)
        else 0 := by
  classical
  have hL :
      (qtUpStep q t p rho).sum (fun nu c ↦ c * qtDualDownStep q t r nu lam) =
        ∑ nu ∈ horizSuperStrips rho p with nu.IsVerticalStrip lam ∧ nu.card - lam.card = r,
          omegaBarLocal q t lam rho nu := by
    rw [qtUpStep, finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    trans ∑ nu ∈ horizSuperStrips rho p,
        psiSkew q t nu rho * qtDualDownStep q t r nu lam
    · exact Finset.sum_congr rfl fun nu _ ↦ Finsupp.sum_single_index (zero_mul _)
    · simp_rw [qtDualDownStep_apply, mem_vertSubStrips, mul_ite, mul_zero, ← Finset.sum_filter,
        omegaBarLocal_def]
  have hR : ∀ p' r' : ℕ,
      (qtDualDownStep q t r' rho).sum (fun mu c ↦ c * qtUpStep q t p' mu lam) =
        ∑ mu ∈ vertSubStrips rho r' with lam.InterlacedBy mu ∧ lam.card - mu.card = p',
          omegaLocal q t lam rho mu := by
    intro p' r'
    rw [qtDualDownStep,
      finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    trans ∑ mu ∈ vertSubStrips rho r',
        phiStarSkew q t rho mu * qtUpStep q t p' mu lam
    · exact Finset.sum_congr rfl fun mu _ ↦ Finsupp.sum_single_index (zero_mul _)
    · simp_rw [qtUpStep_apply, mem_horizSuperStrips, mul_ite, mul_zero, ← Finset.sum_filter,
        omegaLocal_def, mul_comm (phiStarSkew q t rho _)]
  rw [hL, hR p r]
  have hcard_sup_inf : (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card := by
    change (lam.cells ∪ rho.cells).card + (lam.cells ∩ rho.cells).card =
      lam.cells.card + rho.cells.card
    exact Finset.card_union_add_card_inter lam.cells rho.cells
  set a0 := (lam ⊔ rho).card - rho.card
  set b0 := (lam ⊔ rho).card - lam.card
  have hle_sup_l : lam.card ≤ (lam ⊔ rho).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr le_sup_left)
  have hle_sup_r : rho.card ≤ (lam ⊔ rho).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr le_sup_right)
  have hle_inf_l : (lam ⊓ rho).card ≤ lam.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr inf_le_left)
  have hle_inf_r : (lam ⊓ rho).card ≤ rho.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr inf_le_right)
  have ha0 : a0 = lam.card - (lam ⊓ rho).card := by omega
  have hb0 : b0 = rho.card - (lam ⊓ rho).card := by omega
  by_cases hmatch : a0 ≤ p ∧ b0 ≤ r ∧ p - a0 = r - b0
  · obtain ⟨hp, hr, hpr⟩ := hmatch
    set k := p - a0
    have hL_set :
        (horizSuperStrips rho p).filter (fun nu ↦ nu.IsVerticalStrip lam ∧ nu.card - lam.card = r) =
          USet lam rho k := by
      ext nu
      simp only [Finset.mem_filter, mem_horizSuperStrips, mem_USet]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h3, h1, ?_⟩
        have hsup : lam ⊔ rho ≤ nu := sup_le h3.le h1.le
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)]
        change nu.card - (lam ⊔ rho).card = k
        have := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h1.le)
        omega
      · rintro ⟨h1, h2, h3⟩
        have hsup : lam ⊔ rho ≤ nu := sup_le h1.le h2.le
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)] at h3
        change nu.card - (lam ⊔ rho).card = k at h3
        have hnu_sup : (lam ⊔ rho).card ≤ nu.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
        exact ⟨⟨h2, by omega⟩, h1, by omega⟩
    have hR_set : ∀ d : ℕ, d ≤ k →
        (vertSubStrips rho (r - d)).filter
          (fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p - d) = DSet lam rho (k - d) := by
      intro d hd
      ext mu
      simp only [Finset.mem_filter, mem_vertSubStrips, mem_DSet]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h3, h1, ?_⟩
        have hinf : mu ≤ lam ⊓ rho := le_inf h3.le h1.le
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)]
        change (lam ⊓ rho).card - mu.card = k - d
        have := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
        omega
      · rintro ⟨h1, h2, h3⟩
        have hinf : mu ≤ lam ⊓ rho := le_inf h1.le h2.le
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)] at h3
        change (lam ⊓ rho).card - mu.card = k - d at h3
        have hmu_inf : mu.card ≤ (lam ⊓ rho).card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
        exact ⟨⟨h2, by omega⟩, h1, by omega⟩
    have hR0 : (vertSubStrips rho r).filter
        (fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p) = DSet lam rho k := by
      simpa using hR_set 0 (Nat.zero_le k)
    rw [hL_set, hR0]
    rw [← sum_omegaLocal_eq_sum_omegaBarLocal hqt lam rho k]
    by_cases hk0 : k = 0
    · have hD : DSetUnion lam rho 0 = DSet lam rho 0 := by
        ext mu; simp [mem_DSetUnion]
      rw [hk0, hD]
      split_ifs with h11
      · rw [hR (p - 1) (r - 1)]
        have hempty :
            (vertSubStrips rho (r - 1)).filter
              (fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p - 1) = ∅ := by
          ext mu
          simp only [Finset.mem_filter, mem_vertSubStrips, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1, h2⟩, h3, h4⟩
          have hinf : mu.card ≤ (lam ⊓ rho).card :=
            Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf h3.le h1.le))
          omega
        rw [hempty, Finset.sum_empty, add_zero]
      · rw [add_zero]
    · have h11 : 1 ≤ p ∧ 1 ≤ r := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h11 h), hR (p - 1) (r - 1),
        hR_set 1 (by omega)]
      have hDU : DSetUnion lam rho k = DSet lam rho k ∪ DSet lam rho (k - 1) := by
        ext mu; simp [mem_DSetUnion, hk0]
      rw [hDU, Finset.sum_union (disjoint_DSet_pred lam rho hk0)]
  · have hL_empty :
        (horizSuperStrips rho p).filter
          (fun nu ↦ nu.IsVerticalStrip lam ∧ nu.card - lam.card = r) = ∅ := by
      ext nu
      simp only [Finset.mem_filter, mem_horizSuperStrips, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hsup : (lam ⊔ rho).card ≤ nu.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (sup_le h3.le h1.le))
      exact hmatch ⟨by omega, by omega, by omega⟩
    have hR0_empty :
        (vertSubStrips rho r).filter
          (fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p) = ∅ := by
      ext mu
      simp only [Finset.mem_filter, mem_vertSubStrips, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hinf : mu.card ≤ (lam ⊓ rho).card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf h3.le h1.le))
      exact hmatch ⟨by omega, by omega, by omega⟩
    rw [hL_empty, hR0_empty, Finset.sum_empty, Finset.sum_empty, zero_add]
    split_ifs with h11
    · rw [hR (p - 1) (r - 1)]
      have hR1_empty :
          (vertSubStrips rho (r - 1)).filter
            (fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p - 1) = ∅ := by
        ext mu
        simp only [Finset.mem_filter, mem_vertSubStrips, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, h3, h4⟩
        have hinf : mu.card ≤ (lam ⊓ rho).card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf h3.le h1.le))
        exact hmatch ⟨by omega, by omega, by omega⟩
      rw [hR1_empty, Finset.sum_empty]
    · rfl

private theorem ydCoeff_comp_YX {K : Type*} [CommSemiring K]
    (stepX stepY : ℕ → YoungDiagram → (YoungDiagram →₀ K))
    (a b : ℕ) (lam : YoungDiagram) (f : YDSeries2 K) :
    ydCoeff a b lam (seriesOpY stepY (seriesOpX stepX f)) =
      ∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
        (f (a - p) (b - r)).sum fun rho c ↦
          c * (stepX p rho).sum (fun nu d ↦ d * stepY r nu lam) := by
  rw [ydCoeff_seriesOpY]
  trans ∑ r ∈ Finset.range (b + 1), ∑ p ∈ Finset.range (a + 1),
      (f (a - p) (b - r)).sum fun rho c ↦
        c * (stepX p rho).sum (fun nu d ↦ d * stepY r nu lam)
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (∑ p ∈ Finset.range (a + 1),
        (f (a - p) (b - r)).sum fun rho c ↦ c • stepX p rho).sum
          (fun nu d ↦ d * stepY r nu lam) = _
    rw [finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    refine Finsupp.sum_congr fun rho _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun nu _ ↦ by simp only [smul_eq_mul, mul_assoc]
  · exact Finset.sum_comm

private theorem ydCoeff_comp_XY {K : Type*} [CommSemiring K]
    (stepX stepY : ℕ → YoungDiagram → (YoungDiagram →₀ K))
    (a b : ℕ) (lam : YoungDiagram) (f : YDSeries2 K) :
    ydCoeff a b lam (seriesOpX stepX (seriesOpY stepY f)) =
      ∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
        (f (a - p) (b - r)).sum fun rho c ↦
          c * (stepY r rho).sum (fun mu d ↦ d * stepX p mu lam) := by
  rw [ydCoeff_seriesOpX]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (∑ r ∈ Finset.range (b + 1),
      (f (a - p) (b - r)).sum fun rho c ↦ c • stepY r rho).sum
        (fun mu d ↦ d * stepX p mu lam) = _
  rw [finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finsupp.sum_congr fun rho _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun mu _ ↦ by simp only [smul_eq_mul, mul_assoc]

private theorem sum_range_shift_helper {M : Type*} [AddCommMonoid M] (a b : ℕ)
    (g : ℕ → ℕ → M) :
    (∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
      if 1 ≤ p ∧ 1 ≤ r then g (p - 1) (r - 1) else 0) =
      if 1 ≤ a ∧ 1 ≤ b then
        ∑ p ∈ Finset.range a, ∑ r ∈ Finset.range b, g p r
      else 0 := by
  cases a with
  | zero => simp
  | succ a' =>
    cases b with
    | zero => simp
    | succ b' =>
      simp only [Nat.le_add_left, and_self, ↓reduceIte]
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr Nat.zero_lt_one, false_and, ↓reduceIte, Finset.sum_const_zero,
        add_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr Nat.zero_lt_one, and_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp

private theorem seriesOp_comm_addXY {K : Type*} [CommSemiring K]
    (stepX stepY : ℕ → YoungDiagram → (YoungDiagram →₀ K))
    (hstep : ∀ p r rho lam,
      (stepX p rho).sum (fun nu c ↦ c * stepY r nu lam) =
        (stepY r rho).sum (fun mu c ↦ c * stepX p mu lam) +
          if 1 ≤ p ∧ 1 ≤ r then
            (stepY (r - 1) rho).sum (fun mu c ↦ c * stepX (p - 1) mu lam)
          else 0) :
    (seriesOpY stepY).comp (seriesOpX stepX) =
      mulOneAddXY.comp ((seriesOpX stepX).comp (seriesOpY stepY)) := by
  ext1 f
  refine ydSeries2_ext fun a b lam ↦ ?_
  change ydCoeff a b lam (seriesOpY stepY (seriesOpX stepX f)) =
    ydCoeff a b lam (mulOneAddXY (seriesOpX stepX (seriesOpY stepY f)))
  rw [ydCoeff_mulOneAddXY, ydCoeff_comp_YX, ydCoeff_comp_XY]
  have hterm : ∀ p r,
      (f (a - p) (b - r)).sum (fun rho c ↦
        c * (stepX p rho).sum (fun nu d ↦ d * stepY r nu lam)) =
      (f (a - p) (b - r)).sum (fun rho c ↦
        c * (stepY r rho).sum (fun mu d ↦ d * stepX p mu lam)) +
      if 1 ≤ p ∧ 1 ≤ r then
        (f (a - p) (b - r)).sum (fun rho c ↦
          c * (stepY (r - 1) rho).sum (fun mu d ↦ d * stepX (p - 1) mu lam))
      else 0 := by
    intro p r
    simp_rw [hstep p r, mul_add]
    rw [Finsupp.sum_add]
    congr 1
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  have hshift := sum_range_shift_helper a b (fun p r ↦
    (f (a - (p + 1)) (b - (r + 1))).sum fun rho c ↦
      c * (stepY r rho).sum (fun mu d ↦ d * stepX p mu lam))
  have hEq :
      (∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
        if 1 ≤ p ∧ 1 ≤ r then
          (f (a - p) (b - r)).sum fun rho c ↦
            c * (stepY (r - 1) rho).sum (fun mu d ↦ d * stepX (p - 1) mu lam)
        else 0) =
      if 1 ≤ a ∧ 1 ≤ b then
        ∑ p ∈ Finset.range a, ∑ r ∈ Finset.range b,
          (f (a - (p + 1)) (b - (r + 1))).sum fun rho c ↦
            c * (stepY r rho).sum (fun mu d ↦ d * stepX p mu lam)
      else 0 := by
    rw [← hshift]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h11
    · rw [Nat.sub_add_cancel h11.1, Nat.sub_add_cancel h11.2]
    · rfl
  rw [hEq]
  split_ifs with h11
  · rw [ydCoeff_comp_XY, Nat.sub_add_cancel h11.1, Nat.sub_add_cancel h11.2]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : a - (p + 1) = a - 1 - p := by omega
    have h2 : b - (r + 1) = b - 1 - r := by omega
    rw [h1, h2]
  · rfl

/-- Theorem 3.5 (`thm_dual_DU_UD`): for generic `(q, t)`, the `(q, t)`-up and `(q, t)`-dual down
operators satisfy `D*_y(q, t) U_x(q, t) = (1 + x y) U_x(q, t) D*_y(q, t)`. -/
theorem qtDualDownOp_comp_qtUpOp {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) :
    (qtDualDownOp q t).comp (qtUpOp q t) =
      mulOneAddXY.comp ((qtUpOp q t).comp (qtDualDownOp q t)) :=
  seriesOp_comm_addXY (qtUpStep q t) (qtDualDownStep q t) (qt_du_ud_step_eq hqt)

private theorem schur_step_sum_L {R : Type*} [Semiring R] (rho lam : YoungDiagram) (m₁ m₂ : ℕ) :
    (schurUpStep (K := R) m₁ rho).sum (fun nu c ↦ c * schurDualDownStep m₂ nu lam) =
      (((horizSuperStrips rho m₁).filter fun nu ↦ lam ∈ vertSubStrips nu m₂).card : R) := by
  rw [schurUpStep, finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  trans ∑ nu ∈ horizSuperStrips rho m₁, (1 : R) * schurDualDownStep m₂ nu lam
  · exact Finset.sum_congr rfl fun nu _ ↦ Finsupp.sum_single_index (zero_mul _)
  · simp_rw [one_mul, schurDualDownStep_apply, Finset.sum_boole]

private theorem schur_step_sum_R {R : Type*} [Semiring R] (rho lam : YoungDiagram) (m₁ m₂ : ℕ) :
    (schurDualDownStep (K := R) m₂ rho).sum (fun mu c ↦ c * schurUpStep m₁ mu lam) =
      (((vertSubStrips rho m₂).filter fun mu ↦ lam ∈ horizSuperStrips mu m₁).card : R) := by
  rw [schurDualDownStep,
    finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  trans ∑ mu ∈ vertSubStrips rho m₂, (1 : R) * schurUpStep m₁ mu lam
  · exact Finset.sum_congr rfl fun mu _ ↦ Finsupp.sum_single_index (zero_mul _)
  · simp_rw [one_mul, schurUpStep_apply, Finset.sum_boole]

/-- Theorem 2.5 (`thm: Schur commutation relation`), dual-down part:
`D*_y U_x = (1 + x y) U_x D*_y` over any commutative semiring `K`. -/
theorem schurDualDownOp_comp_schurUpOp {K : Type*} [CommSemiring K] :
    (schurDualDownOp (K := K)).comp schurUpOp =
      mulOneAddXY.comp (schurUpOp.comp schurDualDownOp) := by
  refine seriesOp_comm_addXY schurUpStep schurDualDownStep fun p r rho lam ↦ ?_
  have hq := qt_du_ud_step_eq (K := ℝ) (q := 1 / 2) (t := 1 / 2)
    (isGenericQT_real_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)) p r rho lam
  have ht_ne : ∀ k > 0, ((1 / 2 : ℝ) ^ k) ≠ 1 := fun k hk ↦
    ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) hk.ne')
  have hup_diag : ∀ m x, qtUpStep (1 / 2 : ℝ) (1 / 2) m x = schurUpStep m x := fun m x ↦ by
    simp only [qtUpStep, schurUpStep]
    exact Finset.sum_congr rfl fun nu _ ↦ by rw [psiSkew_diag ht_ne]
  have hdn_diag : ∀ m x, qtDualDownStep (1 / 2 : ℝ) (1 / 2) m x = schurDualDownStep m x :=
    fun m x ↦ by
    simp only [qtDualDownStep, schurDualDownStep]
    exact Finset.sum_congr rfl fun mu _ ↦ by rw [phiStarSkew_diag ht_ne]
  simp_rw [hup_diag, hdn_diag] at hq
  rw [schur_step_sum_L, schur_step_sum_R] at hq ⊢
  split_ifs at hq ⊢ with h11
  · rw [schur_step_sum_R] at hq ⊢
    have hN : ((horizSuperStrips rho p).filter fun nu ↦ lam ∈ vertSubStrips nu r).card =
        ((vertSubStrips rho r).filter fun mu ↦ lam ∈ horizSuperStrips mu p).card +
        ((vertSubStrips rho (r - 1)).filter fun mu ↦ lam ∈ horizSuperStrips mu (p - 1)).card := by
      exact_mod_cast hq
    have hK := congrArg (Nat.cast (R := K)) hN
    push_cast at hK
    exact hK
  · rw [add_zero] at hq ⊢
    have hN : ((horizSuperStrips rho p).filter fun nu ↦ lam ∈ vertSubStrips nu r).card =
        ((vertSubStrips rho r).filter fun mu ↦ lam ∈ horizSuperStrips mu p).card := by
      exact_mod_cast hq
    exact congrArg (Nat.cast (R := K)) hN

private theorem ext_of_rowLen_eq {D₁ D₂ : YoungDiagram} (h : ∀ k, D₁.rowLen k = D₂.rowLen k) :
    D₁ = D₂ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h i]

/-- Bijection proving the horizontal-strip commutation relation `(1 - xy) D_y U_x = U_x D_y`
at fixed bidegree `(p, r)`. -/
private theorem horiz_card_comm (p r : ℕ) (rho lam : YoungDiagram) :
    ((horizSuperStrips rho p).filter fun nu ↦ lam ∈ horizSubStrips nu r).card =
    ((horizSubStrips rho r).filter fun mu ↦ lam ∈ horizSuperStrips mu p).card +
    if 1 ≤ p ∧ 1 ≤ r then
      ((horizSuperStrips rho (p - 1)).filter fun nu ↦ lam ∈ horizSubStrips nu (r - 1)).card
    else 0 := by
  classical
  have hfL : ∀ a b, (horizSuperStrips rho a).filter (fun nu ↦ lam ∈ horizSubStrips nu b) =
      (horizSuperStrips rho a).filter fun nu ↦ nu.InterlacedBy lam ∧ nu.card - lam.card = b :=
    fun a b ↦ by ext nu; simp
  have hfR : (horizSubStrips rho r).filter (fun mu ↦ lam ∈ horizSuperStrips mu p) =
      (horizSubStrips rho r).filter fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p := by
    ext mu; simp
  rw [hfL p r, hfR]
  simp_rw [hfL (p - 1) (r - 1)]
  set U := (horizSuperStrips rho p).filter fun nu ↦ nu.InterlacedBy lam ∧ nu.card - lam.card = r
  set U0 := U.filter fun nu ↦ nu.rowLen 0 = max (lam.rowLen 0) (rho.rowLen 0)
  set U1 := U.filter fun nu ↦ max (lam.rowLen 0) (rho.rowLen 0) < nu.rowLen 0
  have hcard_rowsum : ∀ (D : YoungDiagram) (M : ℕ), D.colLen 0 ≤ M →
      D.card = ∑ i : Fin M, D.rowLen i.1 := by
    intro D M hM
    have h1 := YoungDiagram.ofRowLensFin_rowLen D hM
    have h2 := YoungDiagram.card_ofRowLensFin (fun i : Fin M ↦ D.rowLen i.1)
      (fun i j h ↦ D.rowLen_anti i.1 j.1 h)
    rw [h1] at h2
    exact h2
  have hpart : U.card = U0.card + U1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext nu
      simp only [U0, U1, Finset.mem_union, Finset.mem_filter, U, mem_horizSuperStrips]
      constructor
      · intro h
        have h1 := h.1.1.rowLen_le 0
        have h2 := h.2.1.rowLen_le 0
        rcases eq_or_lt_of_le (max_le h2 h1) with heq | hlt
        · exact Or.inl ⟨h, heq.symm⟩
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]
      intro nu h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
  rw [hpart]
  congr 1
  · set N := max (lam.colLen 0) (rho.colLen 0) + 1
    let toMuRow (nu : YoungDiagram) (i : Fin N) : ℕ :=
      max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) +
        min (lam.rowLen i.1) (rho.rowLen i.1) - nu.rowLen (i.1 + 1)
    let toNuRow (mu : YoungDiagram) (i : Fin (N + 1)) : ℕ :=
      match i.1 with
      | 0 => max (lam.rowLen 0) (rho.rowLen 0)
      | k + 1 =>
        max (lam.rowLen (k + 1)) (rho.rowLen (k + 1)) +
          min (lam.rowLen k) (rho.rowLen k) - mu.rowLen k
    have hmu_anti : ∀ nu ∈ U0, Antitone (toMuRow nu) := by
      intro nu hnu i j hij
      have hU := (Finset.mem_filter.mp hnu).1
      rcases Finset.mem_filter.mp hU with ⟨h1, hl1, _⟩
      have hr1 := (mem_horizSuperStrips.mp h1).1
      have hi1 : max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) ≤ nu.rowLen (i.1 + 1) :=
        max_le (hl1.rowLen_le _) (hr1.rowLen_le _)
      have hi2 : nu.rowLen (i.1 + 1) ≤ min (lam.rowLen i.1) (rho.rowLen i.1) :=
        le_min (hl1.rowLen_succ_le _) (hr1.rowLen_succ_le _)
      have hj1 : max (lam.rowLen (j.1 + 1)) (rho.rowLen (j.1 + 1)) ≤ nu.rowLen (j.1 + 1) :=
        max_le (hl1.rowLen_le _) (hr1.rowLen_le _)
      have hj2 : nu.rowLen (j.1 + 1) ≤ min (lam.rowLen j.1) (rho.rowLen j.1) :=
        le_min (hl1.rowLen_succ_le _) (hr1.rowLen_succ_le _)
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hle : i.1 + 1 ≤ j.1 := hlt
        have hstep1 : min (lam.rowLen j.1) (rho.rowLen j.1) ≤
            min (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) :=
          min_le_min (lam.rowLen_anti _ _ hle) (rho.rowLen_anti _ _ hle)
        have hstep2 : min (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) ≤
            max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) := min_le_max
        dsimp only [toMuRow]
        omega
    have hnu_anti : ∀ mu ∈ (horizSubStrips rho r).filter
        (fun mu ↦ lam.InterlacedBy mu ∧ lam.card - mu.card = p), Antitone (toNuRow mu) := by
      intro mu hmu i j hij
      rcases Finset.mem_filter.mp hmu with ⟨h1, hl1, _⟩
      have hr1 := (mem_horizSubStrips.mp h1).1
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · cases hi : i.1 with
        | zero =>
          cases hj : j.1 with
          | zero => omega
          | succ k =>
            simp only [toNuRow, hi, hj]
            have h1k : max (lam.rowLen (k + 1)) (rho.rowLen (k + 1)) ≤ mu.rowLen k :=
              max_le (hl1.rowLen_succ_le k) (hr1.rowLen_succ_le k)
            have h2k : mu.rowLen k ≤ min (lam.rowLen k) (rho.rowLen k) :=
              le_min (hl1.rowLen_le k) (hr1.rowLen_le k)
            have h3k : min (lam.rowLen k) (rho.rowLen k) ≤ max (lam.rowLen 0) (rho.rowLen 0) :=
              le_trans (min_le_left _ _)
                (le_trans (lam.rowLen_anti 0 k (Nat.zero_le k)) (le_max_left _ _))
            omega
        | succ a =>
          cases hj : j.1 with
          | zero => omega
          | succ b =>
            simp only [toNuRow, hi, hj]
            have ha1 : max (lam.rowLen (a + 1)) (rho.rowLen (a + 1)) ≤ mu.rowLen a :=
              max_le (hl1.rowLen_succ_le a) (hr1.rowLen_succ_le a)
            have ha2 : mu.rowLen a ≤ min (lam.rowLen a) (rho.rowLen a) :=
              le_min (hl1.rowLen_le a) (hr1.rowLen_le a)
            have hb1 : max (lam.rowLen (b + 1)) (rho.rowLen (b + 1)) ≤ mu.rowLen b :=
              max_le (hl1.rowLen_succ_le b) (hr1.rowLen_succ_le b)
            have hb2 : mu.rowLen b ≤ min (lam.rowLen b) (rho.rowLen b) :=
              le_min (hl1.rowLen_le b) (hr1.rowLen_le b)
            have hab : a + 1 ≤ b := by omega
            have hle : min (lam.rowLen b) (rho.rowLen b) ≤
                max (lam.rowLen (a + 1)) (rho.rowLen (a + 1)) :=
              le_trans (min_le_min (lam.rowLen_anti _ _ hab) (rho.rowLen_anti _ _ hab)) min_le_max
            omega
    have hsum_lam : lam.card = ∑ i : Fin N, lam.rowLen i.1 := hcard_rowsum lam N (by omega)
    have hsum_rho : rho.card = ∑ i : Fin N, rho.rowLen i.1 := hcard_rowsum rho N (by omega)
    have hrow_zero_N : lam.rowLen N = 0 ∧ rho.rowLen N = 0 :=
      ⟨YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
       YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)⟩
    have hsum_max_min :
        (∑ i : Fin N, (max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) +
          min (lam.rowLen i.1) (rho.rowLen i.1))) + max (lam.rowLen 0) (rho.rowLen 0) =
          lam.card + rho.card := by
      have hshift :
          (∑ i : Fin N, max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1))) +
            max (lam.rowLen 0) (rho.rowLen 0) =
            ∑ i : Fin N, max (lam.rowLen i.1) (rho.rowLen i.1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ max (lam.rowLen (k + 1)) (rho.rowLen (k + 1))) N,
          Fin.sum_univ_eq_sum_range (fun k ↦ max (lam.rowLen k) (rho.rowLen k)) N]
        have h1 := Finset.sum_range_succ' (fun k ↦ max (lam.rowLen k) (rho.rowLen k)) N
        have h2 := Finset.sum_range_succ (fun k ↦ max (lam.rowLen k) (rho.rowLen k)) N
        rw [hrow_zero_N.1, hrow_zero_N.2, max_self, add_zero] at h2
        omega
      rw [Finset.sum_add_distrib, add_right_comm, hshift, ← Finset.sum_add_distrib,
        hsum_lam, hsum_rho, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ max_add_min (lam.rowLen i.1) (rho.rowLen i.1)
    refine Finset.card_bij (fun nu hnu ↦ YoungDiagram.ofRowLensFin (toMuRow nu) (hmu_anti nu hnu))
      ?_ ?_ ?_
    · intro nu hnu
      have hU := (Finset.mem_filter.mp hnu).1
      have hnu0 := (Finset.mem_filter.mp hnu).2
      rcases Finset.mem_filter.mp hU with ⟨h1, hl1, hcard_l⟩
      rcases mem_horizSuperStrips.mp h1 with ⟨hr1, hcard_r⟩
      set mu := YoungDiagram.ofRowLensFin (toMuRow nu) (hmu_anti nu hnu)
      have hmu_row : ∀ k, mu.rowLen k =
          if hk : k < N then toMuRow nu ⟨k, hk⟩ else 0 := fun k ↦ by
        split_ifs with hk
        · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩
        · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
      have hnu_col : nu.colLen 0 ≤ N + 1 := by
        by_contra hlt
        push Not at hlt
        have hmem : (N + 1, 0) ∈ nu := YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have hmem' : (N, 0) ∈ lam := hl1.mem_of_lt (Nat.lt_succ_self N) hmem
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem'
        omega
      have hnu_card : nu.card = max (lam.rowLen 0) (rho.rowLen 0) +
          ∑ i : Fin N, nu.rowLen (i.1 + 1) := by
        rw [hcard_rowsum nu (N + 1) hnu_col, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, hnu0]
      have hmu_card_add : mu.card + ∑ i : Fin N, nu.rowLen (i.1 + 1) =
          ∑ i : Fin N, (max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) +
            min (lam.rowLen i.1) (rho.rowLen i.1)) := by
        rw [YoungDiagram.card_ofRowLensFin, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi2 : nu.rowLen (i.1 + 1) ≤ min (lam.rowLen i.1) (rho.rowLen i.1) :=
          le_min (hl1.rowLen_succ_le _) (hr1.rowLen_succ_le _)
        dsimp only [toMuRow]
        omega
      have hcard_eq : mu.card + nu.card = lam.card + rho.card := by omega
      have hint_l : lam.InterlacedBy mu := by
        rw [YoungDiagram.interlacedBy_iff]; intro k
        rw [hmu_row k]
        split_ifs with hk
        · dsimp only [toMuRow]
          have := hl1.rowLen_le (k + 1); have := hr1.rowLen_le (k + 1)
          have := hl1.rowLen_succ_le k; have := hr1.rowLen_succ_le k
          omega
        · have : lam.rowLen (k + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
      have hint_r : rho.InterlacedBy mu := by
        rw [YoungDiagram.interlacedBy_iff]; intro k
        rw [hmu_row k]
        split_ifs with hk
        · dsimp only [toMuRow]
          have := hl1.rowLen_le (k + 1); have := hr1.rowLen_le (k + 1)
          have := hl1.rowLen_succ_le k; have := hr1.rowLen_succ_le k
          omega
        · have : rho.rowLen (k + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
      have hle_l : mu.card ≤ lam.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint_l.le)
      have hle_r : mu.card ≤ rho.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint_r.le)
      have hle_nl : lam.card ≤ nu.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hl1.le)
      have hle_nr : rho.card ≤ nu.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hr1.le)
      exact Finset.mem_filter.mpr ⟨mem_horizSubStrips.mpr ⟨hint_r, by omega⟩, hint_l, by omega⟩
    · intro nu₁ hnu₁ nu₂ hnu₂ heq
      have hU1 := (Finset.mem_filter.mp hnu₁).1
      have hU2 := (Finset.mem_filter.mp hnu₂).1
      have h01 := (Finset.mem_filter.mp hnu₁).2
      have h02 := (Finset.mem_filter.mp hnu₂).2
      rcases Finset.mem_filter.mp hU1 with ⟨ha1, hb1, _⟩
      rcases Finset.mem_filter.mp hU2 with ⟨ha2, hb2, _⟩
      have hr1 := (mem_horizSuperStrips.mp ha1).1
      have hr2 := (mem_horizSuperStrips.mp ha2).1
      apply ext_of_rowLen_eq
      intro k
      cases k with
      | zero => rw [h01, h02]
      | succ k' =>
        by_cases hk : k' < N
        · have hrow := congrArg (fun D : YoungDiagram ↦ D.rowLen k') heq
          rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k', hk⟩,
            YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k', hk⟩] at hrow
          dsimp only [toMuRow] at hrow
          have := le_min (hb1.rowLen_succ_le k') (hr1.rowLen_succ_le k')
          have := le_min (hb2.rowLen_succ_le k') (hr2.rowLen_succ_le k')
          omega
        · have hz1 : nu₁.rowLen (k' + 1) = 0 := by
            have := hb1.rowLen_succ_le k'
            have h0 : lam.rowLen k' = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
            omega
          have hz2 : nu₂.rowLen (k' + 1) = 0 := by
            have := hb2.rowLen_succ_le k'
            have h0 : lam.rowLen k' = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
            omega
          rw [hz1, hz2]
    · intro mu hmu
      rcases Finset.mem_filter.mp hmu with ⟨h1, hl1, hcard_l⟩
      rcases mem_horizSubStrips.mp h1 with ⟨hr1, hcard_r⟩
      set nu := YoungDiagram.ofRowLensFin (toNuRow mu) (hnu_anti mu hmu)
      have hnu_row : ∀ k, nu.rowLen k =
          if hk : k < N + 1 then toNuRow mu ⟨k, hk⟩ else 0 := fun k ↦ by
        split_ifs with hk
        · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩
        · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
      have hmu_col : mu.colLen 0 ≤ N := by
        have := YoungDiagram.colLen_le_of_le hl1.le 0; omega
      have hnu_card_add : nu.card + mu.card = lam.card + rho.card := by
        have h1s : nu.card = max (lam.rowLen 0) (rho.rowLen 0) +
            ∑ i : Fin N, toNuRow mu i.succ := by
          rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_succ]; rfl
        rw [h1s, hcard_rowsum mu N hmu_col, add_assoc, ← Finset.sum_add_distrib]
        have hsum_eq : ∑ i : Fin N, (toNuRow mu i.succ + mu.rowLen i.1) =
            ∑ i : Fin N, (max (lam.rowLen (i.1 + 1)) (rho.rowLen (i.1 + 1)) +
              min (lam.rowLen i.1) (rho.rowLen i.1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [toNuRow, Fin.val_succ]
          have := le_min (hl1.rowLen_le i.1) (hr1.rowLen_le i.1)
          omega
        rw [hsum_eq, add_comm]
        exact hsum_max_min
      have hint_l : nu.InterlacedBy lam := by
        rw [YoungDiagram.interlacedBy_iff]; intro k
        rw [hnu_row (k + 1), hnu_row k]
        split_ifs with hk1 hk2
        · dsimp only [toNuRow]
          have := hl1.rowLen_succ_le k; have := hr1.rowLen_succ_le k
          have := hl1.rowLen_le k; have := hr1.rowLen_le k
          cases k with
          | zero => dsimp only; omega
          | succ k' =>
            dsimp only
            have := hl1.rowLen_succ_le k'; have := hr1.rowLen_succ_le k'
            have := hl1.rowLen_le k'; have := hr1.rowLen_le k'
            omega
        · omega
        · have hz1 : lam.rowLen k = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
        · have hz1 : lam.rowLen k = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
      have hint_r : nu.InterlacedBy rho := by
        rw [YoungDiagram.interlacedBy_iff]; intro k
        rw [hnu_row (k + 1), hnu_row k]
        split_ifs with hk1 hk2
        · dsimp only [toNuRow]
          have := hl1.rowLen_succ_le k; have := hr1.rowLen_succ_le k
          have := hl1.rowLen_le k; have := hr1.rowLen_le k
          cases k with
          | zero => dsimp only; omega
          | succ k' =>
            dsimp only
            have := hl1.rowLen_succ_le k'; have := hr1.rowLen_succ_le k'
            have := hl1.rowLen_le k'; have := hr1.rowLen_le k'
            omega
        · omega
        · have hz1 : rho.rowLen k = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
        · have hz1 : rho.rowLen k = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
      have hnu0 : nu.rowLen 0 = max (lam.rowLen 0) (rho.rowLen 0) := by
        rw [hnu_row 0, dite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_lt_succ N) h)]
      have hle_ml : mu.card ≤ lam.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hl1.le)
      have hle_mr : mu.card ≤ rho.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hr1.le)
      have hle_nl : lam.card ≤ nu.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint_l.le)
      have hle_nr : rho.card ≤ nu.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint_r.le)
      refine ⟨nu, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_horizSuperStrips.mpr ⟨hint_r, by omega⟩, hint_l, by omega⟩,
          hnu0⟩, ?_⟩
      apply ext_of_rowLen_eq
      intro k
      by_cases hk : k < N
      · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩]
        dsimp only [toMuRow]
        rw [hnu_row (k + 1), dite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_lt_succ hk) h)]
        have := le_min (hl1.rowLen_le k) (hr1.rowLen_le k)
        have := max_le (hl1.rowLen_succ_le k) (hr1.rowLen_succ_le k)
        omega
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
        exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)).symm
  · split_ifs with h11
    · set M0 := max (lam.colLen 0) (rho.colLen 0)
      have hdec_anti : ∀ nu ∈ U1,
          Antitone (fun i : Fin (M0 + 1) ↦ if i.1 = 0 then nu.rowLen 0 - 1 else nu.rowLen i.1) := by
        intro nu hnu i j hij
        rcases Finset.mem_filter.mp hnu with ⟨hU, hgt⟩
        rcases Finset.mem_filter.mp hU with ⟨_, hl1, _⟩
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · dsimp only
          split_ifs with hj0 hi0
          · omega
          · omega
          · have h1 : nu.rowLen 1 ≤ lam.rowLen 0 := hl1.rowLen_succ_le 0
            have h2 : nu.rowLen j.1 ≤ nu.rowLen 1 := nu.rowLen_anti 1 j.1 (by omega)
            have h3 : lam.rowLen 0 ≤ max (lam.rowLen 0) (rho.rowLen 0) := le_max_left _ _
            omega
          · exact nu.rowLen_anti i.1 j.1 hij
      have hinc_anti : ∀ nu ∈ (horizSuperStrips rho (p - 1)).filter
            (fun nu ↦ nu.InterlacedBy lam ∧ nu.card - lam.card = r - 1),
          Antitone (fun i : Fin (M0 + 1) ↦ if i.1 = 0 then nu.rowLen 0 + 1 else nu.rowLen i.1) := by
        intro nu _ i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · dsimp only
          split_ifs with hj0 hi0
          · omega
          · omega
          · have := nu.rowLen_anti 0 j.1 (Nat.zero_le _); omega
          · exact nu.rowLen_anti i.1 j.1 hij
      refine Finset.card_bij
        (fun nu hnu ↦ YoungDiagram.ofRowLensFin
          (fun i : Fin (M0 + 1) ↦ if i.1 = 0 then nu.rowLen 0 - 1 else nu.rowLen i.1)
          (hdec_anti nu hnu))
        ?_ ?_ ?_
      · intro nu hnu
        rcases Finset.mem_filter.mp hnu with ⟨hU, hgt⟩
        rcases Finset.mem_filter.mp hU with ⟨h1, hl1, hcl⟩
        rcases mem_horizSuperStrips.mp h1 with ⟨hr1, hcr⟩
        set nu' := YoungDiagram.ofRowLensFin
          (fun i : Fin (M0 + 1) ↦ if i.1 = 0 then nu.rowLen 0 - 1 else nu.rowLen i.1)
          (hdec_anti nu hnu)
        have hcol_nu : nu.colLen 0 ≤ M0 + 1 := by
          by_contra hlt; push Not at hlt
          have hmem : (M0 + 1, 0) ∈ nu := YoungDiagram.mem_iff_lt_colLen.mpr hlt
          have := YoungDiagram.mem_iff_lt_colLen.mp (hl1.mem_of_lt (Nat.lt_succ_self M0) hmem)
          omega
        have hrow_nu' : ∀ k, nu'.rowLen k =
            if k = 0 then nu.rowLen 0 - 1 else nu.rowLen k := fun k ↦ by
          by_cases hk : k < M0 + 1
          · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
              ite_eq_right_iff.mpr (by omega),
              YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
        have hcard_nu' : nu'.card + 1 = nu.card := by
          rw [YoungDiagram.card_ofRowLensFin, hcard_rowsum nu (M0 + 1) hcol_nu,
            Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
          omega
        have hint_l : nu'.InterlacedBy lam := by
          rw [YoungDiagram.interlacedBy_iff]; intro k
          rw [hrow_nu' (k + 1), hrow_nu' k]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with hk0
          · subst hk0
            have := hl1.rowLen_succ_le 0; have := le_max_left (lam.rowLen 0) (rho.rowLen 0)
            omega
          · exact ⟨hl1.rowLen_succ_le k, hl1.rowLen_le k⟩
        have hint_r : nu'.InterlacedBy rho := by
          rw [YoungDiagram.interlacedBy_iff]; intro k
          rw [hrow_nu' (k + 1), hrow_nu' k]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with hk0
          · subst hk0
            have := hr1.rowLen_succ_le 0; have := le_max_right (lam.rowLen 0) (rho.rowLen 0)
            omega
          · exact ⟨hr1.rowLen_succ_le k, hr1.rowLen_le k⟩
        have hle_l : lam.card ≤ nu'.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint_l.le)
        have hle_r : rho.card ≤ nu'.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint_r.le)
        exact Finset.mem_filter.mpr
          ⟨mem_horizSuperStrips.mpr ⟨hint_r, by omega⟩, hint_l, by omega⟩
      · intro nu₁ hnu₁ nu₂ hnu₂ heq
        rcases Finset.mem_filter.mp hnu₁ with ⟨hU1, hgt1⟩
        rcases Finset.mem_filter.mp hnu₂ with ⟨hU2, hgt2⟩
        rcases Finset.mem_filter.mp hU1 with ⟨_, hl1, _⟩
        rcases Finset.mem_filter.mp hU2 with ⟨_, hl2, _⟩
        have hcol1 : nu₁.colLen 0 ≤ M0 + 1 := by
          by_contra hlt; push Not at hlt
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (hl1.mem_of_lt (Nat.lt_succ_self M0) (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
          omega
        have hcol2 : nu₂.colLen 0 ≤ M0 + 1 := by
          by_contra hlt; push Not at hlt
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (hl2.mem_of_lt (Nat.lt_succ_self M0) (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
          omega
        apply ext_of_rowLen_eq; intro k
        by_cases hk : k < M0 + 1
        · have hr := congrArg (fun D : YoungDiagram ↦ D.rowLen k) heq
          rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩,
            YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩] at hr
          dsimp only at hr
          split_ifs at hr with hk0
          · subst hk0; omega
          · exact hr
        · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
            YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
      · intro nu' hnu'
        rcases Finset.mem_filter.mp hnu' with ⟨h1, hl1, hcl⟩
        rcases mem_horizSuperStrips.mp h1 with ⟨hr1, hcr⟩
        set nu := YoungDiagram.ofRowLensFin
          (fun i : Fin (M0 + 1) ↦ if i.1 = 0 then nu'.rowLen 0 + 1 else nu'.rowLen i.1)
          (hinc_anti nu' hnu')
        have hcol' : nu'.colLen 0 ≤ M0 + 1 := by
          by_contra hlt; push Not at hlt
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (hl1.mem_of_lt (Nat.lt_succ_self M0) (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
          omega
        have hrow_nu : ∀ k, nu.rowLen k =
            if k = 0 then nu'.rowLen 0 + 1 else nu'.rowLen k := fun k ↦ by
          by_cases hk : k < M0 + 1
          · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
              ite_eq_right_iff.mpr (by omega),
              YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
        have hcard_nu : nu.card = nu'.card + 1 := by
          rw [YoungDiagram.card_ofRowLensFin, hcard_rowsum nu' (M0 + 1) hcol',
            Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
          omega
        have hint_l : nu.InterlacedBy lam := by
          rw [YoungDiagram.interlacedBy_iff]; intro k
          rw [hrow_nu (k + 1), hrow_nu k]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with hk0
          · subst hk0
            have := hl1.rowLen_succ_le 0; have := hl1.rowLen_le 0; omega
          · exact ⟨hl1.rowLen_succ_le k, hl1.rowLen_le k⟩
        have hint_r : nu.InterlacedBy rho := by
          rw [YoungDiagram.interlacedBy_iff]; intro k
          rw [hrow_nu (k + 1), hrow_nu k]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          split_ifs with hk0
          · subst hk0
            have := hr1.rowLen_succ_le 0; have := hr1.rowLen_le 0; omega
          · exact ⟨hr1.rowLen_succ_le k, hr1.rowLen_le k⟩
        have hgt : max (lam.rowLen 0) (rho.rowLen 0) < nu.rowLen 0 := by
          rw [hrow_nu 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have := hl1.rowLen_le 0; have := hr1.rowLen_le 0; omega
        have hle_l : lam.card ≤ nu'.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hl1.le)
        have hle_r : rho.card ≤ nu'.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hr1.le)
        refine ⟨nu, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_horizSuperStrips.mpr ⟨hint_r, by omega⟩, hint_l, by omega⟩,
            hgt⟩, ?_⟩
        apply ext_of_rowLen_eq; intro k
        by_cases hk : k < M0 + 1
        · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩]
          dsimp only
          split_ifs with hk0
          · rw [hk0, hrow_nu 0]; simp
          · rw [hrow_nu k, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
        · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
            YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
    · have hempty : U1 = ∅ := by
        ext nu
        simp only [U1, U, Finset.mem_filter, mem_horizSuperStrips, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hgt⟩
        have hrl : lam.rowLen 0 < nu.rowLen 0 := lt_of_le_of_lt (le_max_left _ _) hgt
        have hrr : rho.rowLen 0 < nu.rowLen 0 := lt_of_le_of_lt (le_max_right _ _) hgt
        have hcl : lam.card < nu.card := by
          have : (0, lam.rowLen 0) ∈ nu.cells \ lam.cells :=
            Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hrl,
              fun hm ↦ Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)⟩
          have hpos : 0 < (nu.cells \ lam.cells).card := Finset.card_pos.mpr ⟨_, this⟩
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h3.le)] at hpos
          change 0 < nu.card - lam.card at hpos; omega
        have hcr : rho.card < nu.card := by
          have : (0, rho.rowLen 0) ∈ nu.cells \ rho.cells :=
            Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hrr,
              fun hm ↦ Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)⟩
          have hpos : 0 < (nu.cells \ rho.cells).card := Finset.card_pos.mpr ⟨_, this⟩
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h1.le)] at hpos
          change 0 < nu.card - rho.card at hpos; omega
        omega
      rw [hempty, Finset.card_empty]

/-- Theorem 2.5 (`thm: Schur commutation relation`), ordinary down part:
`(1 - x y) D_y U_x = U_x D_y` (equivalently `D_y U_x = (1 - xy)^{-1} U_x D_y`) over any
commutative ring `K`. -/
theorem mulOneSubXY_comp_schurDownOp_comp_schurUpOp {K : Type*} [CommRing K] :
    mulOneSubXY.comp ((schurDownOp (K := K)).comp schurUpOp) =
      schurUpOp.comp schurDownOp := by
  have hstep : ∀ p r rho lam,
      (schurUpStep (K := K) p rho).sum (fun nu c ↦ c * schurDownStep r nu lam) -
        (if 1 ≤ p ∧ 1 ≤ r then
          (schurUpStep (p - 1) rho).sum (fun nu c ↦ c * schurDownStep (r - 1) nu lam)
        else 0) =
      (schurDownStep r rho).sum (fun mu c ↦ c * schurUpStep p mu lam) := by
    intro p r rho lam
    have hL : ∀ m₁ m₂,
        (schurUpStep (K := K) m₁ rho).sum (fun nu c ↦ c * schurDownStep m₂ nu lam) =
          (((horizSuperStrips rho m₁).filter fun nu ↦ lam ∈ horizSubStrips nu m₂).card : K) := by
      intro m₁ m₂
      rw [schurUpStep,
        finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      trans ∑ nu ∈ horizSuperStrips rho m₁, (1 : K) * schurDownStep m₂ nu lam
      · exact Finset.sum_congr rfl fun nu _ ↦ Finsupp.sum_single_index (zero_mul _)
      · simp_rw [one_mul, schurDownStep_apply, Finset.sum_boole]
    have hR : (schurDownStep (K := K) r rho).sum (fun mu c ↦ c * schurUpStep p mu lam) =
        (((horizSubStrips rho r).filter fun mu ↦ lam ∈ horizSuperStrips mu p).card : K) := by
      rw [schurDownStep,
        finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      trans ∑ mu ∈ horizSubStrips rho r, (1 : K) * schurUpStep p mu lam
      · exact Finset.sum_congr rfl fun mu _ ↦ Finsupp.sum_single_index (zero_mul _)
      · simp_rw [one_mul, schurUpStep_apply, Finset.sum_boole]
    have hc := horiz_card_comm p r rho lam
    rw [hL p r, hR]
    split_ifs at hc ⊢ with h11
    · rw [hL (p - 1) (r - 1)]
      have hcK := congrArg (Nat.cast (R := K)) hc
      push_cast at hcK
      rw [hcK, add_sub_cancel_right]
    · simp only [add_zero] at hc
      rw [hc, sub_zero]
  ext1 f
  refine ydSeries2_ext fun a b lam ↦ ?_
  change ydCoeff a b lam (mulOneSubXY (schurDownOp (schurUpOp f))) =
    ydCoeff a b lam (schurUpOp (schurDownOp f))
  rw [ydCoeff_mulOneSubXY, schurDownOp, schurUpOp, ydCoeff_comp_YX, ydCoeff_comp_XY]
  have hshift := sum_range_shift_helper a b (fun p r ↦
    (f (a - (p + 1)) (b - (r + 1))).sum fun rho c ↦
      c * (schurUpStep p rho).sum (fun nu d ↦ d * schurDownStep r nu lam))
  have hsub_eq2 :
      (∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
        if 1 ≤ p ∧ 1 ≤ r then
          (f (a - p) (b - r)).sum fun rho c ↦
            c * (schurUpStep (p - 1) rho).sum (fun nu d ↦ d * schurDownStep (r - 1) nu lam)
        else 0) =
      if 1 ≤ a ∧ 1 ≤ b then
        ydCoeff (a - 1) (b - 1) lam (seriesOpY schurDownStep (seriesOpX schurUpStep f))
      else 0 := by
    have htmp :
        (∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
          if 1 ≤ p ∧ 1 ≤ r then
            (f (a - p) (b - r)).sum fun rho c ↦
              c * (schurUpStep (p - 1) rho).sum (fun nu d ↦ d * schurDownStep (r - 1) nu lam)
          else 0) =
        ∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (b + 1),
          if 1 ≤ p ∧ 1 ≤ r then
            (f (a - ((p - 1) + 1)) (b - ((r - 1) + 1))).sum fun rho c ↦
              c * (schurUpStep (p - 1) rho).sum (fun nu d ↦ d * schurDownStep (r - 1) nu lam)
          else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h11
      · rw [Nat.sub_add_cancel h11.1, Nat.sub_add_cancel h11.2]
      · rfl
    rw [htmp, hshift]
    split_ifs with h11
    · rw [ydCoeff_comp_YX, Nat.sub_add_cancel h11.1, Nat.sub_add_cancel h11.2]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : a - (p + 1) = a - 1 - p := by omega
      have h2 : b - (r + 1) = b - 1 - r := by omega
      rw [h1, h2]
    · rfl
  rw [← hsub_eq2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdiff :
      (f (a - p) (b - r)).sum (fun rho c ↦
        c * (schurUpStep p rho).sum (fun nu d ↦ d * schurDownStep r nu lam)) -
      (if 1 ≤ p ∧ 1 ≤ r then
        (f (a - p) (b - r)).sum fun rho c ↦
          c * (schurUpStep (p - 1) rho).sum (fun nu d ↦ d * schurDownStep (r - 1) nu lam)
      else 0) =
      (f (a - p) (b - r)).sum fun rho c ↦
        c * ((schurUpStep p rho).sum (fun nu d ↦ d * schurDownStep r nu lam) -
          if 1 ≤ p ∧ 1 ≤ r then
            (schurUpStep (p - 1) rho).sum (fun nu d ↦ d * schurDownStep (r - 1) nu lam)
          else 0) := by
    simp_rw [mul_sub]
    rw [Finsupp.sum_sub]
    congr 1
    split_ifs <;> simp
  rw [hdiff]
  exact Finsupp.sum_congr fun rho _ ↦ by rw [hstep p r rho lam]

end UpDownOperators

end Papers.arxiv_2403_16243
