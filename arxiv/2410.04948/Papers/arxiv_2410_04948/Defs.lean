module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v1, https://arxiv.org/abs/2410.04948v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section 2 & Section 3 Foundations: Spectral Sets, Tiling, and Weak Tiling

This module formalizes the foundational definitions, identities, and general lemmas from
Section 2 and the start of Section 3 of Kiss, Londner, Matolcsi, and Somlai,
*A lonely weak tile* (`arXiv:2410.04948`):

1. **Fourier Transform, Indicators, and Convolution on Finite Abelian Groups**
   (`main.tex:148, 186`):
   - `setIndicator`, `diracDelta`, `fourierTransform`
     ($\hat{f}(\gamma) = \sum_{x \in E} f(x)\gamma(x)$),
     connected to `AddChar.dft` and `AddChar.discreteConv`.
2. **Tiles, Spectral Sets, Weak Tiling, and Positive-Definite Weak Tiling**
   (`main.tex:148–200`, Definition 3.1):
   - `IsTileWith`, `IsTile`, unique translational decomposition, and $|X| \mid |E|$.
   - `IsPairwiseOrthogonalOn`, orthogonal character cardinality bound $|S| \le |X|$,
     `IsSpectrum`, and `IsSpectral`.
   - `WeaklyTiles`, `WeaklyTilesComplement`, `IsPdTilingWeight`, `PdTilesWeakly` (Definition 3.1),
     and `PdTiles`.
   - Proof that every pd-tiling of $E$ by $X$ yields a weak tiling of $X^c$ by $X$
     (`PdTilesWeakly.weaklyTilesComplement`, `main.tex:196`).
   - Proofs of the recalled literature facts from `[kms]` (`main.tex:164, 168, 200`): every tile
     in a finite abelian group pd-tiles $E$ (`IsTile.pdTilesWeakly`) and every spectral set in a
     finite abelian group pd-tiles $E$ (`IsSpectral.pdTilesWeakly`).
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2410_04948

/-! ### 1. Indicators, Dirac Masses, and Fourier Transform on Finite Abelian Groups -/

/-- Complex-valued indicator function $1_X : E \to \mathbb{C}$ of a subset $X \subseteq E$. -/
noncomputable def setIndicator {E : Type*} (X : Set E) (x : E) : ℂ :=
  X.indicator (1 : E → ℂ) x

theorem setIndicator_def {E : Type*} (X : Set E) :
    setIndicator X = X.indicator (1 : E → ℂ) := by rfl

@[simp]
theorem setIndicator_apply {E : Type*} (X : Set E) (x : E) :
    setIndicator X x = X.indicator (1 : E → ℂ) x := by rfl

theorem setIndicator_apply_ite {E : Type*} (X : Set E) [DecidablePred (· ∈ X)] (x : E) :
    setIndicator X x = if x ∈ X then 1 else 0 := by
  simp [setIndicator, Set.indicator_apply]

theorem setIndicator_univ {E : Type*} (x : E) :
    setIndicator (Set.univ : Set E) x = 1 := by
  simp [setIndicator]

theorem setIndicator_empty {E : Type*} (x : E) :
    setIndicator (∅ : Set E) x = 0 := by
  simp [setIndicator]

theorem setIndicator_compl {E : Type*} (X : Set E) (x : E) :
    setIndicator Xᶜ x = 1 - setIndicator X x := by
  classical
  by_cases hx : x ∈ X <;> simp [setIndicator, hx]

/-- Dirac point mass $\delta_{x_0} : E \to \mathbb{C}$ at $x_0 \in E$. -/
def diracDelta {E : Type*} [DecidableEq E] (x₀ : E) (x : E) : ℂ :=
  if x = x₀ then 1 else 0

theorem diracDelta_def {E : Type*} [DecidableEq E] (x₀ : E) :
    diracDelta x₀ = fun x ↦ if x = x₀ then 1 else 0 := by rfl

@[simp]
theorem diracDelta_apply {E : Type*} [DecidableEq E] (x₀ x : E) :
    diracDelta x₀ x = if x = x₀ then 1 else 0 := by rfl

section FiniteAbelianFourier

variable {E : Type*} [AddCommGroup E] [Fintype E]

theorem discreteConv_diracDelta_left [DecidableEq E] (x₀ : E) (f : E → ℂ) (x : E) :
    AddChar.discreteConv (diracDelta x₀) f x = f (x - x₀) := by
  simp [AddChar.discreteConv_apply]

theorem discreteConv_diracDelta_right [DecidableEq E] (f : E → ℂ) (x₀ : E) (x : E) :
    AddChar.discreteConv f (diracDelta x₀) x = f (x - x₀) := by
  rw [AddChar.discreteConv_comm, discreteConv_diracDelta_left]

theorem setIndicator_vadd_eq_discreteConv_diracDelta [DecidableEq E] (h₀ : E) (X : Set E) :
    setIndicator ((h₀ + ·) '' X) = AddChar.discreteConv (diracDelta h₀) (setIndicator X) := by
  ext x
  rw [discreteConv_diracDelta_left]
  have hmem : x ∈ (h₀ + ·) '' X ↔ x - h₀ ∈ X := by
    simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, add_sub_cancel_left]; exact hy,
      fun hx ↦ ⟨x - h₀, hx, add_sub_cancel h₀ x⟩⟩
  by_cases hx : x - h₀ ∈ X
  · have hx' : x ∈ (h₀ + ·) '' X := hmem.mpr hx
    rw [setIndicator_apply, Set.indicator_of_mem hx', setIndicator_apply, Set.indicator_of_mem hx,
      Pi.one_apply, Pi.one_apply]
  · have hx' : x ∉ (h₀ + ·) '' X := fun h ↦ hx (hmem.mp h)
    rw [setIndicator_apply, Set.indicator_of_notMem hx', setIndicator_apply,
      Set.indicator_of_notMem hx]

/-- The paper's Fourier transform $\hat{f}(\gamma) = \sum_{x \in E} f(x)\gamma(x)$ on a finite
abelian group $E$ (`main.tex:186`). -/
def fourierTransform (f : E → ℂ) (γ : AddChar E ℂ) : ℂ :=
  ∑ x : E, f x * γ x

theorem fourierTransform_def (f : E → ℂ) :
    fourierTransform f = fun γ : AddChar E ℂ ↦ ∑ x : E, f x * γ x := by rfl

@[simp]
theorem fourierTransform_apply (f : E → ℂ) (γ : AddChar E ℂ) :
    fourierTransform f γ = ∑ x : E, f x * γ x := by rfl

/-- Compatibility with `AddChar.dft`: $\hat{f}(\gamma) = (\mathcal{F}_E f)(-\gamma)$. -/
theorem fourierTransform_eq_dft_neg (f : E → ℂ) (γ : AddChar E ℂ) :
    fourierTransform f γ = AddChar.dft f (-γ) := by
  rw [fourierTransform_apply, AddChar.dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [AddChar.neg_apply, neg_neg, smul_eq_mul, mul_comm]

theorem dft_eq_fourierTransform_neg (f : E → ℂ) (γ : AddChar E ℂ) :
    AddChar.dft f γ = fourierTransform f (-γ) := by
  rw [fourierTransform_eq_dft_neg, neg_neg]

theorem fourierTransform_injective :
    Function.Injective (fourierTransform : (E → ℂ) → AddChar E ℂ → ℂ) := by
  intro f g hfg
  apply AddChar.dft_injective
  ext γ
  rw [dft_eq_fourierTransform_neg, dft_eq_fourierTransform_neg, hfg]

@[simp]
theorem fourierTransform_zero : fourierTransform (0 : E → ℂ) = 0 := by
  ext γ; simp

theorem fourierTransform_add (f g : E → ℂ) :
    fourierTransform (f + g) = fourierTransform f + fourierTransform g := by
  ext γ; simp [add_mul, Finset.sum_add_distrib]

theorem fourierTransform_sub (f g : E → ℂ) :
    fourierTransform (f - g) = fourierTransform f - fourierTransform g := by
  ext γ; simp [sub_mul, Finset.sum_sub_distrib]

theorem fourierTransform_smul (c : ℂ) (f : E → ℂ) :
    fourierTransform (c • f) = c • fourierTransform f := by
  ext γ; simp [mul_assoc, ← Finset.mul_sum]

theorem fourierTransform_apply_zero (f : E → ℂ) :
    fourierTransform f 0 = ∑ x : E, f x := by
  simp

theorem fourierTransform_discreteConv_apply (f g : E → ℂ) (γ : AddChar E ℂ) :
    fourierTransform (AddChar.discreteConv f g) γ =
      fourierTransform f γ * fourierTransform g γ := by
  rw [fourierTransform_eq_dft_neg, AddChar.dft_discreteConv_apply,
    ← fourierTransform_eq_dft_neg, ← fourierTransform_eq_dft_neg]

theorem fourierTransform_discreteConv (f g : E → ℂ) :
    fourierTransform (AddChar.discreteConv f g) =
      fourierTransform f * fourierTransform g := by
  ext γ; exact fourierTransform_discreteConv_apply f g γ

theorem discreteConv_assoc (f g h : E → ℂ) :
    AddChar.discreteConv (AddChar.discreteConv f g) h =
      AddChar.discreteConv f (AddChar.discreteConv g h) := by
  apply fourierTransform_injective
  ext γ
  rw [fourierTransform_discreteConv_apply, fourierTransform_discreteConv_apply,
    fourierTransform_discreteConv_apply, fourierTransform_discreteConv_apply, mul_assoc]

theorem discreteConv_smul_left (c : ℂ) (f g : E → ℂ) :
    AddChar.discreteConv (c • f) g = c • AddChar.discreteConv f g := by
  ext x
  simp [AddChar.discreteConv_apply, Finset.mul_sum, mul_assoc]

theorem discreteConv_smul_right (c : ℂ) (f g : E → ℂ) :
    AddChar.discreteConv f (c • g) = c • AddChar.discreteConv f g := by
  ext x
  simp [AddChar.discreteConv_apply, Finset.mul_sum, mul_left_comm]

theorem discreteConv_add_left (f₁ f₂ g : E → ℂ) :
    AddChar.discreteConv (f₁ + f₂) g =
      AddChar.discreteConv f₁ g + AddChar.discreteConv f₂ g := by
  ext x
  simp [AddChar.discreteConv_apply, add_mul, Finset.sum_add_distrib]

theorem discreteConv_add_right (f g₁ g₂ : E → ℂ) :
    AddChar.discreteConv f (g₁ + g₂) =
      AddChar.discreteConv f g₁ + AddChar.discreteConv f g₂ := by
  ext x
  simp [AddChar.discreteConv_apply, mul_add, Finset.sum_add_distrib]

theorem discreteConv_sub_right (f g₁ g₂ : E → ℂ) :
    AddChar.discreteConv f (g₁ - g₂) =
      AddChar.discreteConv f g₁ - AddChar.discreteConv f g₂ := by
  ext x
  simp [AddChar.discreteConv_apply, mul_sub, Finset.sum_sub_distrib]

theorem fourierTransform_setIndicator_apply (X : Set E) [DecidablePred (· ∈ X)]
    (γ : AddChar E ℂ) :
    fourierTransform (setIndicator X) γ = ∑ x ∈ Finset.univ.filter (· ∈ X), γ x := by
  rw [fourierTransform_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ X <;> simp [setIndicator, hx]

theorem fourierTransform_setIndicator_zero (X : Set E) :
    fourierTransform (setIndicator X) 0 = (X.ncard : ℂ) := by
  classical
  rw [fourierTransform_setIndicator_apply]
  simp [Set.ncard_eq_toFinset_card', Set.toFinset_card]

theorem fourierTransform_setIndicator_univ (γ : AddChar E ℂ) [Decidable (γ = 0)] :
    fourierTransform (setIndicator (Set.univ : Set E)) γ =
      if γ = 0 then (Fintype.card E : ℂ) else 0 := by
  simp [fourierTransform_apply, AddChar.sum_eq_ite]

/-! ### 2. Tiling, Spectral Sets, Weak Tiling, and Positive-Definite Weak Tiling -/

/-- A subset $X \subseteq E$ tiles $E$ with translation set $\Lambda \subseteq E$ if $X$ is
nonempty and $1_X * 1_\Lambda = 1_E$ (`main.tex:148`). -/
def IsTileWith (X Λ : Set E) : Prop :=
  X.Nonempty ∧ AddChar.discreteConv (setIndicator X) (setIndicator Λ) = setIndicator Set.univ

theorem isTileWith_def (X Λ : Set E) :
    IsTileWith X Λ =
      (X.Nonempty ∧
        AddChar.discreteConv (setIndicator X) (setIndicator Λ) = setIndicator Set.univ) := by
  rfl

@[simp]
theorem isTileWith_iff (X Λ : Set E) :
    IsTileWith X Λ ↔
      X.Nonempty ∧
        AddChar.discreteConv (setIndicator X) (setIndicator Λ) = setIndicator Set.univ := by
  rfl

/-- A subset $X \subseteq E$ is a tile in $E$ if there exists a translation set
$\Lambda \subseteq E$ such that $1_X * 1_\Lambda = 1_E$ (`main.tex:148`). -/
def IsTile (X : Set E) : Prop :=
  ∃ Λ : Set E, IsTileWith X Λ

theorem isTile_def (X : Set E) :
    IsTile X = ∃ Λ : Set E, IsTileWith X Λ := by rfl

@[simp]
theorem isTile_iff (X : Set E) :
    IsTile X ↔ ∃ Λ : Set E, IsTileWith X Λ := by rfl

theorem IsTileWith.ncard_mul_ncard {X Λ : Set E} (h : IsTileWith X Λ) :
    X.ncard * Λ.ncard = Fintype.card E := by
  have h0 := congr_fun (congr_arg fourierTransform h.2) 0
  rw [fourierTransform_discreteConv_apply, fourierTransform_setIndicator_zero,
    fourierTransform_setIndicator_zero, fourierTransform_setIndicator_univ] at h0
  simp only [↓reduceIte] at h0
  exact_mod_cast h0

theorem IsTileWith.nonempty_right {X Λ : Set E} (h : IsTileWith X Λ) :
    Λ.Nonempty := by
  rw [← Set.ncard_pos (Set.toFinite Λ)]
  have hmul := h.ncard_mul_ncard
  rcases h.1 with ⟨x₀, _⟩
  have hE : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨x₀⟩
  by_contra h0
  have hΛ0 : Λ.ncard = 0 := by omega
  rw [hΛ0, mul_zero] at hmul
  omega

theorem IsTile.ncard_dvd_card {X : Set E} (h : IsTile X) :
    X.ncard ∣ Fintype.card E := by
  rcases h with ⟨Λ, hΛ⟩
  exact ⟨Λ.ncard, hΛ.ncard_mul_ncard.symm⟩

/-- Pointwise convolution characterization of `IsTileWith` in terms of fiber cardinality. -/
theorem discreteConv_setIndicator_apply (X Λ : Set E)
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Λ)] (e : E) :
    AddChar.discreteConv (setIndicator X) (setIndicator Λ) e =
      ((Finset.univ.filter fun y : E ↦ y ∈ X ∧ e - y ∈ Λ).card : ℂ) := by
  rw [AddChar.discreteConv_apply, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ X <;> by_cases hye : e - y ∈ Λ <;>
    simp [setIndicator, hy, hye]

theorem isTileWith_iff_unique_translate (X Λ : Set E) :
    IsTileWith X Λ ↔
      X.Nonempty ∧ ∀ e : E, ∃! m : E, m ∈ Λ ∧ e - m ∈ X := by
  classical
  rw [isTileWith_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun e ↦ ?_
  rw [AddChar.discreteConv_comm, discreteConv_setIndicator_apply, setIndicator_univ]
  have hcast :
      (((Finset.univ.filter fun m : E ↦ m ∈ Λ ∧ e - m ∈ X).card : ℕ) : ℂ) = (1 : ℕ) ↔
        (Finset.univ.filter fun m : E ↦ m ∈ Λ ∧ e - m ∈ X).card = 1 := Nat.cast_inj
  rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, hcast, Finset.card_eq_one]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
    · have : m ∈ Finset.univ.filter (fun m : E ↦ m ∈ Λ ∧ e - m ∈ X) := by
        rw [hm]; exact Finset.mem_singleton_self m
      exact (Finset.mem_filter.mp this).2
    · have : m' ∈ Finset.univ.filter (fun m : E ↦ m ∈ Λ ∧ e - m ∈ X) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m', hm'⟩
      rw [hm, Finset.mem_singleton] at this
      exact this
  · rintro ⟨m, hm, huniq⟩
    refine ⟨m, Finset.ext fun m' ↦ ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ huniq m' h.2, fun h ↦ ⟨Finset.mem_univ m', h ▸ hm⟩⟩

/-- A set of characters $S \subseteq \hat{E}$ is pairwise orthogonal on $X \subseteq E$ if
$\hat{1}_X(\gamma_1 - \gamma_2) = 0$ for all distinct $\gamma_1, \gamma_2 \in S$
(`main.tex:152`). -/
def IsPairwiseOrthogonalOn (X : Set E) (S : Set (AddChar E ℂ)) : Prop :=
  S.Pairwise fun γ₁ γ₂ ↦ fourierTransform (setIndicator X) (γ₁ - γ₂) = 0

theorem isPairwiseOrthogonalOn_def (X : Set E) (S : Set (AddChar E ℂ)) :
    IsPairwiseOrthogonalOn X S =
      (S.Pairwise fun γ₁ γ₂ ↦ fourierTransform (setIndicator X) (γ₁ - γ₂) = 0) := by
  rfl

@[simp]
theorem isPairwiseOrthogonalOn_iff (X : Set E) (S : Set (AddChar E ℂ)) :
    IsPairwiseOrthogonalOn X S ↔
      S.Pairwise fun γ₁ γ₂ ↦ fourierTransform (setIndicator X) (γ₁ - γ₂) = 0 := by
  rfl

theorem IsPairwiseOrthogonalOn.mono {X : Set E} {S₁ S₂ : Set (AddChar E ℂ)}
    (h : IsPairwiseOrthogonalOn X S₂) (hsub : S₁ ⊆ S₂) :
    IsPairwiseOrthogonalOn X S₁ :=
  Set.Pairwise.mono hsub h

/-- Any set of characters $S \subseteq \hat{E}$ that are pairwise orthogonal on a nonempty set
$X \subseteq E$ has cardinality at most $|X|$ (`main.tex:367, 394`). -/
theorem IsPairwiseOrthogonalOn.ncard_le {X : Set E} {S : Set (AddChar E ℂ)}
    (hX : X.Nonempty) (h : IsPairwiseOrthogonalOn X S) :
    S.ncard ≤ X.ncard := by
  classical
  have hXpos : (X.ncard : ℂ) ≠ 0 := by
    exact_mod_cast ((Set.ncard_pos (Set.toFinite X)).mpr hX).ne'
  let v : S → (X → ℂ) := fun γ x ↦ γ.1 x.1
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc γ₀
    have hsum : ∑ x : E with x ∈ X, (∑ γ : S, c γ • γ.1 x) * (-γ₀.1) x = 0 := by
      have h0 : ∀ x ∈ X, (∑ γ : S, c γ • γ.1 x) = 0 := by
        intro x hx
        have := congr_fun hc ⟨x, hx⟩
        simpa [v] using this
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [h0 x (Finset.mem_filter.mp hx).2, zero_mul]
    have hswap :
        (∑ x : E with x ∈ X, (∑ γ : S, c γ • γ.1 x) * (-γ₀.1) x) =
          ∑ γ : S, c γ * fourierTransform (setIndicator X) (γ.1 - γ₀.1) := by
      have hrew (x : E) :
          (∑ γ : S, c γ • γ.1 x) * (-γ₀.1) x =
            ∑ γ : S, c γ * (γ.1 - γ₀.1) x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [smul_eq_mul, mul_assoc, sub_eq_add_neg, AddChar.add_apply]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.mul_sum, fourierTransform_setIndicator_apply]
    rw [hswap] at hsum
    have hsingle :
        (∑ γ : S, c γ * fourierTransform (setIndicator X) (γ.1 - γ₀.1)) =
          c γ₀ * (X.ncard : ℂ) := by
      rw [Finset.sum_eq_single γ₀]
      · rw [sub_self, fourierTransform_setIndicator_zero]
      · intro γ _ hne
        have horth : fourierTransform (setIndicator X) (γ.1 - γ₀.1) = 0 :=
          h γ.2 γ₀.2 (Subtype.coe_ne_coe.mpr hne)
        rw [horth, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ γ₀)).elim
    rw [hsingle] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hXpos
  have hcard := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' X,
    Set.toFinset_card, Set.toFinset_card]
  exact hcard

/-- A set of characters $S \subseteq \hat{E}$ is a spectrum of $X \subseteq E$ if $X$ is nonempty,
$|S| = |X|$, and the elements of $S$ are pairwise orthogonal on $X$ (`main.tex:152`). -/
def IsSpectrum (X : Set E) (S : Set (AddChar E ℂ)) : Prop :=
  X.Nonempty ∧ S.ncard = X.ncard ∧ IsPairwiseOrthogonalOn X S

theorem isSpectrum_def (X : Set E) (S : Set (AddChar E ℂ)) :
    IsSpectrum X S = (X.Nonempty ∧ S.ncard = X.ncard ∧ IsPairwiseOrthogonalOn X S) := by rfl

@[simp]
theorem isSpectrum_iff (X : Set E) (S : Set (AddChar E ℂ)) :
    IsSpectrum X S ↔ X.Nonempty ∧ S.ncard = X.ncard ∧ IsPairwiseOrthogonalOn X S := by rfl

/-- A subset $X \subseteq E$ is spectral in $E$ if it admits a spectrum $S \subseteq \hat{E}$
(`main.tex:152`). -/
def IsSpectral (X : Set E) : Prop :=
  ∃ S : Set (AddChar E ℂ), IsSpectrum X S

theorem isSpectral_def (X : Set E) :
    IsSpectral X = ∃ S : Set (AddChar E ℂ), IsSpectrum X S := by rfl

@[simp]
theorem isSpectral_iff (X : Set E) :
    IsSpectral X ↔ ∃ S : Set (AddChar E ℂ), IsSpectrum X S := by rfl

/-- A set $X \subseteq E$ weakly tiles a set $D \subseteq E$ if there exists a nonnegative function
$\mu : E \to \mathbb{R}$ such that $1_X * \mu = 1_D$ (`main.tex:164`). -/
def WeaklyTiles (X D : Set E) : Prop :=
  ∃ μ : E → ℝ, (∀ x : E, 0 ≤ μ x) ∧
    AddChar.discreteConv (setIndicator X) (fun x ↦ (μ x : ℂ)) = setIndicator D

theorem weaklyTiles_def (X D : Set E) :
    WeaklyTiles X D =
      (∃ μ : E → ℝ, (∀ x : E, 0 ≤ μ x) ∧
        AddChar.discreteConv (setIndicator X) (fun x ↦ (μ x : ℂ)) = setIndicator D) := by rfl

@[simp]
theorem weaklyTiles_iff (X D : Set E) :
    WeaklyTiles X D ↔
      ∃ μ : E → ℝ, (∀ x : E, 0 ≤ μ x) ∧
        AddChar.discreteConv (setIndicator X) (fun x ↦ (μ x : ℂ)) = setIndicator D := by rfl

/-- A set $X \subseteq E$ tiles its complement $X^c$ weakly (`main.tex:164`). -/
def WeaklyTilesComplement (X : Set E) : Prop :=
  WeaklyTiles X Xᶜ

theorem weaklyTilesComplement_def (X : Set E) :
    WeaklyTilesComplement X = WeaklyTiles X Xᶜ := by rfl

@[simp]
theorem weaklyTilesComplement_iff (X : Set E) :
    WeaklyTilesComplement X ↔ WeaklyTiles X Xᶜ := by rfl

/-- A function $h : E \to \mathbb{R}$ is a positive-definite weak tiling weight for $X \subseteq E$
(Definition 3.1, `main.tex:192–194`) if $h \ge 0$, $h(0) = 1$, $1_X * h = 1_E$, and $\hat{h} \ge 0$
(i.e. $\hat{h}(\gamma)$ is real and nonnegative for every $\gamma \in \hat{E}$). -/
def IsPdTilingWeight (X : Set E) (h : E → ℝ) : Prop :=
  (∀ x : E, 0 ≤ h x) ∧
    h 0 = 1 ∧
    AddChar.discreteConv (setIndicator X) (fun x ↦ (h x : ℂ)) = setIndicator Set.univ ∧
    ∀ γ : AddChar E ℂ,
      0 ≤ (fourierTransform (fun x ↦ (h x : ℂ)) γ).re ∧
        (fourierTransform (fun x ↦ (h x : ℂ)) γ).im = 0

theorem isPdTilingWeight_def (X : Set E) (h : E → ℝ) :
    IsPdTilingWeight X h =
      ((∀ x : E, 0 ≤ h x) ∧
        h 0 = 1 ∧
        AddChar.discreteConv (setIndicator X) (fun x ↦ (h x : ℂ)) = setIndicator Set.univ ∧
        ∀ γ : AddChar E ℂ,
          0 ≤ (fourierTransform (fun x ↦ (h x : ℂ)) γ).re ∧
            (fourierTransform (fun x ↦ (h x : ℂ)) γ).im = 0) := by rfl

@[simp]
theorem isPdTilingWeight_iff (X : Set E) (h : E → ℝ) :
    IsPdTilingWeight X h ↔
      (∀ x : E, 0 ≤ h x) ∧
        h 0 = 1 ∧
        AddChar.discreteConv (setIndicator X) (fun x ↦ (h x : ℂ)) = setIndicator Set.univ ∧
        ∀ γ : AddChar E ℂ,
          0 ≤ (fourierTransform (fun x ↦ (h x : ℂ)) γ).re ∧
            (fourierTransform (fun x ↦ (h x : ℂ)) γ).im = 0 := by rfl

/-- **Definition 3.1** (`main.tex:192–194`): A set $X \subseteq E$ pd-tiles $E$ weakly (abbreviated
"$X$ pd-tiles $E$") if there exists a nonnegative function $h : E \to \mathbb{R}$ with $h(0) = 1$,
$1_X * h = 1_E$, and $\hat{h} \ge 0$. -/
def PdTilesWeakly (X : Set E) : Prop :=
  ∃ h : E → ℝ, IsPdTilingWeight X h

theorem pdTilesWeakly_def (X : Set E) :
    PdTilesWeakly X = ∃ h : E → ℝ, IsPdTilingWeight X h := by rfl

@[simp]
theorem pdTilesWeakly_iff (X : Set E) :
    PdTilesWeakly X ↔ ∃ h : E → ℝ, IsPdTilingWeight X h := by rfl

/-- Abbreviated terminology "$X$ pd-tiles $E$" from Definition 3.1 (`main.tex:193–194`). -/
abbrev PdTiles (X : Set E) : Prop := PdTilesWeakly X

/-- **Section 3 Observation** (`main.tex:196`): If $X$ pd-tiles $E$, then $X$ tiles its complement
$X^c$ weakly (via $\mu = h - \delta_0$, using $h(0) = 1$). -/
theorem PdTilesWeakly.weaklyTilesComplement {X : Set E} (hpd : PdTilesWeakly X) :
    WeaklyTilesComplement X := by
  classical
  rcases hpd with ⟨h, hh_nonneg, hh0, hh_conv, _⟩
  let μ : E → ℝ := fun x ↦ if x = 0 then 0 else h x
  refine ⟨μ, fun x ↦ ?_, ?_⟩
  · dsimp [μ]
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, hh_nonneg x]
  · have hsplit :
        (fun x : E ↦ (μ x : ℂ)) = (fun x : E ↦ (h x : ℂ)) - diracDelta 0 := by
      ext x
      dsimp [μ]
      by_cases hx : x = 0 <;> simp [diracDelta, hx, hh0]
    rw [hsplit, discreteConv_sub_right, hh_conv]
    ext x
    rw [Pi.sub_apply, discreteConv_diracDelta_right, sub_zero, setIndicator_compl,
      setIndicator_univ]

/-- **Section 3 Recalled Property 1** (`main.tex:168, 200`, recalling `[kms]`): If $X \subseteq E$
is a tile in a finite abelian group $E$, then $X$ pd-tiles $E$. -/
theorem IsTile.pdTilesWeakly {X : Set E} (htile : IsTile X) :
    PdTilesWeakly X := by
  classical
  rcases htile with ⟨Λ, hΛ⟩
  have hΛ_pos : 0 < (Λ.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite Λ)).mpr hΛ.nonempty_right
  let indΛR : E → ℝ := fun x ↦ if x ∈ Λ then 1 else 0
  let h : E → ℝ := fun x ↦ (Λ.ncard : ℝ)⁻¹ * ∑ y : E, indΛR y * indΛR (y - x)
  have hC :
      (fun x : E ↦ (h x : ℂ)) =
        ((Λ.ncard : ℂ)⁻¹) •
          AddChar.discreteConv (setIndicator Λ) (fun x ↦ setIndicator Λ (-x)) := by
    ext x
    simp only [h, Pi.smul_apply, smul_eq_mul, AddChar.discreteConv_apply, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have : -(x - y) = y - x := by abel
    rw [this]
    by_cases hy : y ∈ Λ <;> by_cases hyx : y - x ∈ Λ <;>
      simp [indΛR, setIndicator, hy, hyx]
  refine ⟨h, fun x ↦ ?_, ?_, ?_, fun γ ↦ ?_⟩
  · refine mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (Finset.sum_nonneg fun y _ ↦ ?_)
    have h1 : 0 ≤ indΛR y := by dsimp [indΛR]; split_ifs <;> norm_num
    have h2 : 0 ≤ indΛR (y - x) := by dsimp [indΛR]; split_ifs <;> norm_num
    exact mul_nonneg h1 h2
  · dsimp [h]
    have hsum : (∑ y : E, indΛR y * indΛR (y - 0)) = (Λ.ncard : ℝ) := by
      have : (∑ y : E, indΛR y * indΛR (y - 0)) =
          ∑ y ∈ Finset.univ.filter (· ∈ Λ), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ Λ <;> simp [indΛR, hy]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card' Λ,
        Set.toFinset_card]
      simp
    rw [hsum, inv_mul_cancel₀ hΛ_pos.ne']
  · rw [hC, discreteConv_smul_right, ← discreteConv_assoc, hΛ.2]
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, AddChar.discreteConv_apply, setIndicator_univ, one_mul]
    have hsum : (∑ y : E, setIndicator Λ (-(x - y))) = (Λ.ncard : ℂ) := by
      have : (∑ y : E, setIndicator Λ (-(x - y))) = ∑ z : E, setIndicator Λ z :=
        Fintype.sum_equiv ((Equiv.subLeft x).trans (Equiv.neg E)) _ _ fun y ↦ by
          simp [Equiv.subLeft_apply]
      rw [this, ← fourierTransform_apply_zero, fourierTransform_setIndicator_zero]
    rw [hsum, inv_mul_cancel₀ (by exact_mod_cast hΛ_pos.ne')]
  · have hFour :
        fourierTransform (fun x : E ↦ (h x : ℂ)) γ =
          (((Λ.ncard : ℝ)⁻¹ * ‖fourierTransform (setIndicator Λ) γ‖ ^ 2 : ℝ) : ℂ) := by
      have hneg :
          fourierTransform (fun x : E ↦ setIndicator Λ (-x)) γ =
            star (fourierTransform (setIndicator Λ) γ) := by
        rw [fourierTransform_apply, fourierTransform_apply]
        change (∑ x : E, setIndicator Λ (-x) * γ x) =
          (starRingEnd ℂ) (∑ x : E, setIndicator Λ x * γ x)
        rw [map_sum]
        refine Fintype.sum_equiv (Equiv.neg E) _ _ fun x ↦ ?_
        simp only [Equiv.neg_apply, map_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
        by_cases hx : -x ∈ Λ <;> simp [setIndicator, hx]
      rw [hC, fourierTransform_smul, Pi.smul_apply, smul_eq_mul,
        fourierTransform_discreteConv_apply, hneg, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [hFour, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (sq_nonneg _), rfl⟩

theorem IsTile.weaklyTilesComplement {X : Set E} (htile : IsTile X) :
    WeaklyTilesComplement X :=
  htile.pdTilesWeakly.weaklyTilesComplement

/-- **Section 3 Recalled Property 2** (`main.tex:164, 200`, recalling `[kms]`): If $X \subseteq E$
is a spectral set in a finite abelian group $E$, then $X$ pd-tiles $E$. -/
theorem IsSpectral.pdTilesWeakly {X : Set E} (hspec : IsSpectral X) :
    PdTilesWeakly X := by
  classical
  rcases hspec with ⟨S, hX_ne, hS_card, hS_orth⟩
  have hS_pos : 0 < (S.ncard : ℝ) := by
    rw [hS_card]
    exact_mod_cast (Set.ncard_pos (Set.toFinite X)).mpr hX_ne
  let Sfin : Finset (AddChar E ℂ) := Finset.univ.filter (· ∈ S)
  have hSfin_card : Sfin.card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card' S, Set.toFinset_card, Fintype.card_ofFinset]
  let h : E → ℝ := fun x ↦ ((S.ncard : ℝ) ^ 2)⁻¹ * ‖∑ γ ∈ Sfin, γ (-x)‖ ^ 2
  have hC (x : E) :
      (h x : ℂ) =
        (((S.ncard : ℂ) ^ 2)⁻¹) *
          ∑ γ₁ ∈ Sfin, ∑ γ₂ ∈ Sfin, (γ₂ - γ₁) x := by
    dsimp [h]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hFour (γ : AddChar E ℂ) :
      fourierTransform (fun x : E ↦ (h x : ℂ)) γ =
        (((S.ncard : ℂ) ^ 2)⁻¹) * (Fintype.card E : ℂ) *
          ((Sfin.filter fun γ₁ ↦ γ₁ - γ ∈ Sfin).card : ℂ) := by
    rw [fourierTransform_apply]
    have hexp :
        (∑ x : E, (h x : ℂ) * γ x) =
          (((S.ncard : ℂ) ^ 2)⁻¹) *
            ∑ γ₁ ∈ Sfin, ∑ γ₂ ∈ Sfin, ∑ x : E, (γ₂ - γ₁) x * γ x := by
      simp_rw [hC, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hexp, mul_assoc]
    congr 1
    trans ∑ γ₁ ∈ Sfin, ∑ γ₂ ∈ Sfin,
        if γ₁ - γ₂ = γ then (Fintype.card E : ℂ) else 0
    · refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
      have hterm : (∑ x : E, (γ₂ - γ₁) x * γ x) = ∑ x : E, ((γ₂ - γ₁) + γ) x :=
        Finset.sum_congr rfl fun x _ ↦ by rw [AddChar.add_apply]
      rw [hterm, AddChar.sum_eq_ite]
      have heq : (γ₂ - γ₁ + γ = 0) ↔ (γ₁ - γ₂ = γ) := by
        constructor <;> intro h0
        · calc
            γ₁ - γ₂ = -(γ₂ - γ₁ + γ) + γ := by abel
            _ = -0 + γ := by rw [h0]
            _ = γ := by abel
        · rw [← h0]; abel
      by_cases hcond : γ₁ - γ₂ = γ <;> simp [heq, hcond]
    · rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      by_cases hmem : γ₁ - γ ∈ Sfin
      · simp only [hmem, ↓reduceIte, Nat.cast_one, mul_one]
        rw [Finset.sum_eq_single (γ₁ - γ)]
        · simp
        · intro γ₂ _ hne
          have hne' : γ₁ - γ₂ ≠ γ := fun heq ↦ hne (by rw [← heq]; abel)
          simp [hne']
        · intro habs; exact (habs hmem).elim
      · simp only [hmem, ↓reduceIte, Nat.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun γ₂ hγ₂ ↦ ?_
        have hne' : γ₁ - γ₂ ≠ γ := fun heq ↦ hmem (by rwa [← heq, sub_sub_cancel])
        simp [hne']
  refine ⟨h, fun x ↦ ?_, ?_, ?_, fun γ ↦ ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  · dsimp [h]
    have h0 : (∑ γ ∈ Sfin, γ (-0)) = (S.ncard : ℂ) := by
      simp [hSfin_card]
    rw [h0, Complex.norm_natCast, inv_mul_cancel₀ (pow_ne_zero 2 hS_pos.ne')]
  · apply fourierTransform_injective
    ext γ
    rw [fourierTransform_discreteConv_apply, hFour, fourierTransform_setIndicator_univ]
    by_cases hγ : γ = 0
    · subst hγ
      simp only [↓reduceIte, fourierTransform_setIndicator_zero, sub_zero,
        Finset.filter_true_of_mem (fun _ h ↦ h), hSfin_card, hS_card]
      have hX_ne0 : (X.ncard : ℂ) ≠ 0 := by
        exact_mod_cast ((Set.ncard_pos (Set.toFinite X)).mpr hX_ne).ne'
      field_simp [hX_ne0]
    · simp only [hγ, ↓reduceIte]
      by_cases hfilt : (Sfin.filter fun γ₁ ↦ γ₁ - γ ∈ Sfin).Nonempty
      · rcases hfilt with ⟨γ₁, hγ₁⟩
        rw [Finset.mem_filter] at hγ₁
        have hγ₁S : γ₁ ∈ S := (Finset.mem_filter.mp hγ₁.1).2
        have hγ₂S : γ₁ - γ ∈ S := (Finset.mem_filter.mp hγ₁.2).2
        have hne : γ₁ ≠ γ₁ - γ := fun heq ↦ hγ (sub_eq_self.mp heq.symm)
        have horth : fourierTransform (setIndicator X) (γ₁ - (γ₁ - γ)) = 0 :=
          hS_orth hγ₁S hγ₂S hne
        rw [sub_sub_cancel] at horth
        rw [horth, zero_mul]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hfilt, Finset.card_empty, Nat.cast_zero,
          mul_zero, mul_zero]
  · have hFourR :
        fourierTransform (fun x : E ↦ (h x : ℂ)) γ =
          ((((S.ncard : ℝ) ^ 2)⁻¹ * (Fintype.card E : ℝ) *
            ((Sfin.filter fun γ₁ ↦ γ₁ - γ ∈ Sfin).card : ℝ) : ℝ) : ℂ) := by
      rw [hFour]; push_cast; rfl
    rw [hFourR, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    positivity

theorem IsSpectral.weaklyTilesComplement {X : Set E} (hspec : IsSpectral X) :
    WeaklyTilesComplement X :=
  hspec.pdTilesWeakly.weaklyTilesComplement

end FiniteAbelianFourier

end Papers.arxiv_2410_04948
