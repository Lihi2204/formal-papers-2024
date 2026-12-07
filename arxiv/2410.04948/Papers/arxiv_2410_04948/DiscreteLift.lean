module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04948.NonSpectralTile
public import Papers.arxiv_2410_04948.SpectralNonTile
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Discrete Lifting from Finite Abelian Groups to $\mathbb{Z}^d$

Formalization of the Section 3 discrete lifting step of Kiss, Londner, Matolcsi, and Somlai,
*A lonely weak tile* (`arXiv:2410.04948`), under standard Lean axioms:

1. Group-isomorphism transport (`dualAddEquiv`, `isTile_image_addEquiv_iff`,
   `isSpectral_image_addEquiv_iff`, `pdTilesWeakly_image_addEquiv_iff`,
   `weaklyTilesComplement_image_addEquiv_iff`).
2. Product-of-cyclic-groups carrier `ProdZMod N`, characters `charProdZMod`/`charProdZModEquiv`,
   `projZMod`, `boxSection`, `discreteBoxLift`, `periodGrid`, `liftedSet`, and `liftedFinset`.
3. Discrete $\mathbb{Z}^d$ tiling, spectrality, weak tiling, and positive-definite tiling; both
   `boxPeriodicWeight` (giving `WeaklyTilesComplementZ`, with counterexample
   `not_isPositiveDefiniteZ_boxPeriodicWeight_two` to positive definiteness at $k = 2$) and the
   Fejér-tapered `fejerPeriodicWeight` (giving `IsPdTilingWeightZ` and `PdTilesZ`).
4. Elementary proofs of the discrete lifting theorems (`not_isTileZ_liftedSet_of_not_isTile` and
   `not_isSpectralZ_liftedSet_of_not_isSpectral`).
5. Concrete CRT isomorphism `groupEAddEquiv : (GroupG q × GroupH p) ≃+ ProdZMod (boxDims p q)`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2410_04948

/-! ### 1. Transport of Tiling, Spectrality, and PD-Tiling Along Group Isomorphisms -/

section AddEquivTransport

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]

/-- Pullback isomorphism of dual character groups induced by `e : E₁ ≃+ E₂`. -/
def dualAddEquiv (e : E₁ ≃+ E₂) : AddChar E₂ ℂ ≃+ AddChar E₁ ℂ where
  toFun γ := γ.compAddMonoidHom e.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv γ := by ext y; simp
  right_inv χ := by ext x; simp
  map_add' γ₁ γ₂ := by ext x; simp
theorem dualAddEquiv_def (e : E₁ ≃+ E₂) :
    (dualAddEquiv e : AddChar E₂ ℂ → AddChar E₁ ℂ) =
      fun γ ↦ γ.compAddMonoidHom e.toAddMonoidHom := by rfl
@[simp] theorem dualAddEquiv_apply (e : E₁ ≃+ E₂) (γ : AddChar E₂ ℂ) (x : E₁) :
    dualAddEquiv e γ x = γ (e x) := by rfl
@[simp] theorem dualAddEquiv_symm_apply (e : E₁ ≃+ E₂) (χ : AddChar E₁ ℂ) (y : E₂) :
    (dualAddEquiv e).symm χ y = χ (e.symm y) := by rfl

theorem setIndicator_image_addEquiv (e : E₁ ≃+ E₂) (X : Set E₁) (y : E₂) :
    setIndicator (e '' X) y = setIndicator X (e.symm y) := by
  classical
  have hmem : y ∈ e '' X ↔ e.symm y ∈ X :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hx ↦ ⟨e.symm y, hx, e.apply_symm_apply y⟩⟩
  by_cases hy : e.symm y ∈ X <;> simp [setIndicator_apply, hy, hmem]

variable [Fintype E₁] [Fintype E₂]

theorem fourierTransform_comp_addEquiv (e : E₁ ≃+ E₂) (f : E₁ → ℂ) (γ : AddChar E₂ ℂ) :
    fourierTransform (fun y ↦ f (e.symm y)) γ = fourierTransform f (dualAddEquiv e γ) := by
  rw [fourierTransform_apply, fourierTransform_apply]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ fun y ↦ by simp

theorem discreteConv_comp_addEquiv (e : E₁ ≃+ E₂) (f g : E₁ → ℂ) (y : E₂) :
    AddChar.discreteConv (fun z ↦ f (e.symm z)) (fun z ↦ g (e.symm z)) y =
      AddChar.discreteConv f g (e.symm y) := by
  rw [AddChar.discreteConv_apply, AddChar.discreteConv_apply]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ fun z ↦ by simp [map_sub]

theorem isTileWith_image_addEquiv_iff (e : E₁ ≃+ E₂) (X Λ : Set E₁) :
    IsTileWith (e '' X) (e '' Λ) ↔ IsTileWith X Λ := by
  rw [isTileWith_iff, isTileWith_iff]
  refine and_congr Set.image_nonempty ?_
  rw [show setIndicator (e '' X) = fun y ↦ setIndicator X (e.symm y) from
      funext (setIndicator_image_addEquiv e X),
    show setIndicator (e '' Λ) = fun y ↦ setIndicator Λ (e.symm y) from
      funext (setIndicator_image_addEquiv e Λ)]
  exact ⟨fun h ↦ funext fun x ↦ by
      have hy := congr_fun h (e x)
      rw [discreteConv_comp_addEquiv, e.symm_apply_apply] at hy; simpa using hy,
    fun h ↦ funext fun y ↦ by rw [discreteConv_comp_addEquiv, h]; simp⟩

theorem isTile_image_addEquiv_iff (e : E₁ ≃+ E₂) (X : Set E₁) :
    IsTile (e '' X) ↔ IsTile X := by
  rw [isTile_iff, isTile_iff]
  refine ⟨fun ⟨Λ₂, hΛ₂⟩ ↦ ⟨e.symm '' Λ₂, (isTileWith_image_addEquiv_iff e X _).mp ?_⟩,
    fun ⟨Λ₁, hΛ₁⟩ ↦ ⟨e '' Λ₁, (isTileWith_image_addEquiv_iff e X Λ₁).mpr hΛ₁⟩⟩
  rwa [show e '' (e.symm '' Λ₂) = Λ₂ by ext y; simp [Set.mem_image]]

theorem isSpectrum_image_addEquiv_iff (e : E₁ ≃+ E₂) (X : Set E₁) (S : Set (AddChar E₂ ℂ)) :
    IsSpectrum (e '' X) S ↔ IsSpectrum X (dualAddEquiv e '' S) := by
  have hft (γ : AddChar E₂ ℂ) : fourierTransform (setIndicator (e '' X)) γ =
      fourierTransform (setIndicator X) (dualAddEquiv e γ) := by
    rw [show setIndicator (e '' X) = fun y ↦ setIndicator X (e.symm y) from
      funext (setIndicator_image_addEquiv e X), fourierTransform_comp_addEquiv]
  rw [isSpectrum_iff, isSpectrum_iff, Set.image_nonempty,
    Set.ncard_image_of_injective X e.injective,
    Set.ncard_image_of_injective S (dualAddEquiv e).injective,
    isPairwiseOrthogonalOn_iff, isPairwiseOrthogonalOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩ hne
    have h0 := hS hγ₁ hγ₂ (fun heq ↦ hne (congr_arg (dualAddEquiv e) heq))
    dsimp only at h0; rwa [hft, map_sub] at h0
  · intro γ₁ hγ₁ γ₂ hγ₂ hne; rw [hft, map_sub]
    exact hS ⟨γ₁, hγ₁, rfl⟩ ⟨γ₂, hγ₂, rfl⟩ (fun heq ↦ hne ((dualAddEquiv e).injective heq))

theorem isSpectral_image_addEquiv_iff (e : E₁ ≃+ E₂) (X : Set E₁) :
    IsSpectral (e '' X) ↔ IsSpectral X := by
  rw [isSpectral_iff, isSpectral_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨dualAddEquiv e '' S, (isSpectrum_image_addEquiv_iff e X S).mp hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨(dualAddEquiv e).symm '' S, ?_⟩⟩
  rw [isSpectrum_image_addEquiv_iff, show dualAddEquiv e '' ((dualAddEquiv e).symm '' S) = S by
    ext χ; simp [Set.mem_image]]
  exact hS

theorem isPdTilingWeight_image_addEquiv_iff (e : E₁ ≃+ E₂) (X : Set E₁) (h : E₂ → ℝ) :
    IsPdTilingWeight (e '' X) h ↔ IsPdTilingWeight X (fun x ↦ h (e x)) := by
  rw [isPdTilingWeight_iff, isPdTilingWeight_iff]
  have hX : setIndicator (e '' X) = fun y ↦ setIndicator X (e.symm y) :=
    funext (setIndicator_image_addEquiv e X)
  have hconv_eq (y : E₂) :
      AddChar.discreteConv (setIndicator (e '' X)) (fun z ↦ (h z : ℂ)) y =
        AddChar.discreteConv (setIndicator X) (fun x ↦ (h (e x) : ℂ)) (e.symm y) := by
    simpa [hX] using discreteConv_comp_addEquiv e (setIndicator X) (fun x ↦ (h (e x) : ℂ)) y
  have hft_eq (γ : AddChar E₂ ℂ) :
      fourierTransform (fun y ↦ (h y : ℂ)) γ =
        fourierTransform (fun x ↦ (h (e x) : ℂ)) (dualAddEquiv e γ) := by
    simpa using fourierTransform_comp_addEquiv e (fun x ↦ (h (e x) : ℂ)) γ
  refine and_congr ⟨fun hp x ↦ hp (e x), fun hp y ↦ by simpa using hp (e.symm y)⟩
    (and_congr (by simp [map_zero]) (and_congr ?_ ?_))
  · exact ⟨fun hc ↦ funext fun x ↦ by
        have hy := congr_fun hc (e x); rw [hconv_eq, e.symm_apply_apply] at hy; simpa using hy,
      fun hc ↦ funext fun y ↦ by rw [hconv_eq, hc]; simp⟩
  · exact ⟨fun hft χ ↦ by
        have := hft ((dualAddEquiv e).symm χ)
        rwa [hft_eq, (dualAddEquiv e).apply_symm_apply] at this,
      fun hft γ ↦ by rw [hft_eq]; exact hft (dualAddEquiv e γ)⟩

theorem pdTilesWeakly_image_addEquiv_iff (e : E₁ ≃+ E₂) (X : Set E₁) :
    PdTilesWeakly (e '' X) ↔ PdTilesWeakly X := by
  rw [pdTilesWeakly_iff, pdTilesWeakly_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨fun x ↦ h (e x), (isPdTilingWeight_image_addEquiv_iff e X h).mp hh⟩,
    fun ⟨h, hh⟩ ↦ ⟨fun y ↦ h (e.symm y),
      (isPdTilingWeight_image_addEquiv_iff e X _).mpr (by simpa using hh)⟩⟩

theorem weaklyTilesComplement_image_addEquiv_iff (e : E₁ ≃+ E₂) (X : Set E₁) :
    WeaklyTilesComplement (e '' X) ↔ WeaklyTilesComplement X := by
  rw [weaklyTilesComplement_iff, weaklyTilesComplement_iff, weaklyTiles_iff, weaklyTiles_iff]
  have hX : setIndicator (e '' X) = fun y ↦ setIndicator X (e.symm y) :=
    funext (setIndicator_image_addEquiv e X)
  have hXc : setIndicator (e '' X)ᶜ = fun y ↦ setIndicator Xᶜ (e.symm y) := by
    ext y; rw [setIndicator_compl, setIndicator_compl, setIndicator_image_addEquiv]
  refine ⟨fun ⟨μ, hnn, hc⟩ ↦ ⟨fun x ↦ μ (e x), fun x ↦ hnn (e x), funext fun x ↦ ?_⟩,
    fun ⟨μ, hnn, hc⟩ ↦ ⟨fun y ↦ μ (e.symm y), fun y ↦ hnn (e.symm y), funext fun y ↦ ?_⟩⟩
  · have h1 : AddChar.discreteConv (setIndicator (e '' X)) (fun z ↦ (μ z : ℂ)) (e x) =
        AddChar.discreteConv (setIndicator X) (fun z ↦ (μ (e z) : ℂ)) x := by
      simpa [hX] using discreteConv_comp_addEquiv e (setIndicator X) (fun z ↦ (μ (e z) : ℂ)) (e x)
    have hy := congr_fun hc (e x); rw [h1, hXc] at hy; simpa using hy
  · rw [hX, hXc, ← hc]; exact discreteConv_comp_addEquiv e (setIndicator X) (fun z ↦ (μ z : ℂ)) y

end AddEquivTransport

/-! ### 2. Product-of-Cyclic-Groups Carrier `ProdZMod N` and Box Lifting to $\mathbb{Z}^d$ -/

/-- The finite abelian group $\prod_{j < d} \mathbb{Z}_{N_j}$. -/
abbrev ProdZMod {d : ℕ} (N : Fin d → ℕ) : Type := ∀ j : Fin d, ZMod (N j)

section ProdZModBasic

variable {d : ℕ} (N : Fin d → ℕ)

/-- Coordinatewise quotient homomorphism $\mathbb{Z}^d \to \prod_{j < d} \mathbb{Z}_{N_j}$. -/
def projZMod : (Fin d → ℤ) →+ ProdZMod N where
  toFun x j := (x j : ZMod (N j))
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp
theorem projZMod_def :
    (projZMod N : (Fin d → ℤ) → ProdZMod N) = fun x j ↦ (x j : ZMod (N j)) := by rfl
@[simp] theorem projZMod_apply (x : Fin d → ℤ) (j : Fin d) :
    projZMod N x j = (x j : ZMod (N j)) := by rfl

/-- Canonical section of `projZMod N` into the discrete box $\prod_j \{0, \dots, N_j - 1\}$. -/
def boxSection (g : ProdZMod N) : Fin d → ℤ := fun j ↦ ((g j).val : ℤ)
theorem boxSection_def : boxSection N = fun g j ↦ ((g j).val : ℤ) := by rfl
@[simp] theorem boxSection_apply (g : ProdZMod N) (j : Fin d) :
    boxSection N g j = ((g j).val : ℤ) := by rfl

/-- Canonical lift of $P_G \subseteq \prod_j \mathbb{Z}_{N_j}$ into the discrete box
$\prod_j \{0, \dots, N_j - 1\} \subset \mathbb{Z}^d$. -/
def discreteBoxLift (P_G : Set (ProdZMod N)) : Set (Fin d → ℤ) := boxSection N '' P_G
theorem discreteBoxLift_def (P_G : Set (ProdZMod N)) :
    discreteBoxLift N P_G = boxSection N '' P_G := by rfl
@[simp] theorem mem_discreteBoxLift_iff (P_G : Set (ProdZMod N)) (x : Fin d → ℤ) :
    x ∈ discreteBoxLift N P_G ↔ ∃ g ∈ P_G, boxSection N g = x := by rfl
/-- The period grid $T(k) = \prod_j \{0, N_j, \dots, (k - 1) N_j\} \subset \mathbb{Z}^d$. -/
def periodGrid (k : ℕ) : Set (Fin d → ℤ) :=
  {t : Fin d → ℤ | ∀ j, ∃ r : ℕ, r < k ∧ t j = ((r * N j : ℕ) : ℤ)}
@[simp] theorem mem_periodGrid_iff (k : ℕ) (t : Fin d → ℤ) :
    t ∈ periodGrid N k ↔ ∀ j, ∃ r : ℕ, r < k ∧ t j = ((r * N j : ℕ) : ℤ) := by rfl
/-- Grid shift vector $m \mapsto (m_j N_j)_{j < d}$. -/
def gridVec {k : ℕ} (m : Fin d → Fin k) : Fin d → ℤ := fun j ↦ (((m j : ℕ) * N j : ℕ) : ℤ)
theorem gridVec_def {k : ℕ} (m : Fin d → Fin k) :
    gridVec N m = fun j ↦ (((m j : ℕ) * N j : ℕ) : ℤ) := by rfl
@[simp] theorem gridVec_apply {k : ℕ} (m : Fin d → Fin k) (j : Fin d) :
    gridVec N m j = (((m j : ℕ) * N j : ℕ) : ℤ) := by rfl
@[simp] theorem projZMod_gridVec {k : ℕ} (m : Fin d → Fin k) :
    projZMod N (gridVec N m) = 0 := by ext j; simp
theorem gridVec_mem_periodGrid {k : ℕ} (m : Fin d → Fin k) : gridVec N m ∈ periodGrid N k :=
  fun j ↦ ⟨(m j : ℕ), (m j).2, rfl⟩
theorem projZMod_eq_zero_of_mem_periodGrid {k : ℕ} {t : Fin d → ℤ} (ht : t ∈ periodGrid N k) :
    projZMod N t = 0 := by ext j; rcases ht j with ⟨r, _, htj⟩; simp [htj]
/-- The lifted set $P(k) = P + T(k) \subset \mathbb{Z}^d$. -/
def liftedSet (P_G : Set (ProdZMod N)) (k : ℕ) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | (∀ j, 0 ≤ x j ∧ x j < ((k * N j : ℕ) : ℤ)) ∧ projZMod N x ∈ P_G}
@[simp] theorem mem_liftedSet_iff (P_G : Set (ProdZMod N)) (k : ℕ) (x : Fin d → ℤ) :
    x ∈ liftedSet N P_G k ↔
      (∀ j, 0 ≤ x j ∧ x j < ((k * N j : ℕ) : ℤ)) ∧ projZMod N x ∈ P_G := by rfl

variable [∀ j, NeZero (N j)]

/-- Standard frequency-indexed additive character on `ProdZMod N`. -/
noncomputable def charProdZMod (γ : ProdZMod N) : AddChar (ProdZMod N) ℂ where
  toFun x := ∏ j : Fin d, ZMod.stdAddChar (γ j * x j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp_rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
theorem charProdZMod_def (γ : ProdZMod N) :
    (charProdZMod N γ : ProdZMod N → ℂ) = fun x ↦ ∏ j : Fin d, ZMod.stdAddChar (γ j * x j) := by
  rfl
@[simp] theorem charProdZMod_apply (γ x : ProdZMod N) :
    charProdZMod N γ x = ∏ j : Fin d, ZMod.stdAddChar (γ j * x j) := by rfl
@[simp] theorem charProdZMod_zero : charProdZMod N 0 = 0 := by ext x; simp

theorem charProdZMod_add (γ₁ γ₂ : ProdZMod N) :
    charProdZMod N (γ₁ + γ₂) = charProdZMod N γ₁ + charProdZMod N γ₂ := by
  ext x; simp only [charProdZMod_apply, AddChar.add_apply, Pi.add_apply, add_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem charProdZMod_neg (γ : ProdZMod N) : charProdZMod N (-γ) = -charProdZMod N γ := by
  ext x; simp only [charProdZMod_apply, AddChar.neg_apply, Pi.neg_apply, neg_mul, mul_neg]

theorem charProdZMod_sub (γ₁ γ₂ : ProdZMod N) :
    charProdZMod N (γ₁ - γ₂) = charProdZMod N γ₁ - charProdZMod N γ₂ := by
  rw [sub_eq_add_neg, charProdZMod_add, charProdZMod_neg, ← sub_eq_add_neg]

theorem charProdZMod_injective : Function.Injective (charProdZMod N) := by
  intro γ₁ γ₂ h; ext j
  let ej : ProdZMod N := fun i ↦ if hij : i = j then hij ▸ (1 : ZMod (N j)) else 0
  have hj := DFunLike.congr_fun h ej; simp only [charProdZMod_apply] at hj
  have hsingle (γ : ProdZMod N) :
      (∏ i : Fin d, ZMod.stdAddChar (γ i * ej i)) = ZMod.stdAddChar (γ j) := by
    rw [Finset.prod_eq_single j]
    · simp [ej]
    · exact fun i _ hij ↦ by simp [ej, hij]
    · exact fun habs ↦ (habs (Finset.mem_univ j)).elim
  rw [hsingle γ₁, hsingle γ₂] at hj; exact ZMod.injective_stdAddChar hj

/-- Canonical Pontryagin self-duality isomorphism `ProdZMod N ≃+ AddChar (ProdZMod N) ℂ`. -/
noncomputable def charProdZModEquiv : ProdZMod N ≃+ AddChar (ProdZMod N) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := charProdZMod N, map_zero' := charProdZMod_zero N, map_add' := charProdZMod_add N } :
      ProdZMod N →+ AddChar (ProdZMod N) ℂ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨charProdZMod_injective N, AddChar.card_eq.symm⟩)
theorem charProdZModEquiv_def :
    (charProdZModEquiv N : ProdZMod N → AddChar (ProdZMod N) ℂ) = charProdZMod N := by rfl
@[simp] theorem charProdZModEquiv_apply (γ : ProdZMod N) :
    charProdZModEquiv N γ = charProdZMod N γ := by rfl

@[simp] theorem projZMod_boxSection (g : ProdZMod N) :
    projZMod N (boxSection N g) = g := by ext j; simp
theorem boxSection_injective : Function.Injective (boxSection N) := fun _ _ h ↦ by
  have := congr_arg (projZMod N) h; simpa using this
theorem boxSection_mem_box (g : ProdZMod N) (j : Fin d) :
    0 ≤ boxSection N g j ∧ boxSection N g j < (N j : ℤ) :=
  ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt (g j))⟩
theorem ncard_discreteBoxLift (P_G : Set (ProdZMod N)) :
    (discreteBoxLift N P_G).ncard = P_G.ncard :=
  Set.ncard_image_of_injective P_G (boxSection_injective N)

theorem liftedSet_decomp_unique {P_G : Set (ProdZMod N)} {k : ℕ} {p₁ p₂ t₁ t₂ : Fin d → ℤ}
    (hp₁ : p₁ ∈ discreteBoxLift N P_G) (hp₂ : p₂ ∈ discreteBoxLift N P_G)
    (ht₁ : t₁ ∈ periodGrid N k) (ht₂ : t₂ ∈ periodGrid N k) (h : p₁ + t₁ = p₂ + t₂) :
    p₁ = p₂ ∧ t₁ = t₂ := by
  rcases hp₁ with ⟨g₁, _, rfl⟩; rcases hp₂ with ⟨g₂, _, rfl⟩
  have hproj := congr_arg (projZMod N) h
  simp only [map_add, projZMod_boxSection, projZMod_eq_zero_of_mem_periodGrid N ht₁,
    projZMod_eq_zero_of_mem_periodGrid N ht₂, add_zero] at hproj
  subst hproj; exact ⟨rfl, add_left_cancel h⟩

theorem liftedSet_eq_add (P_G : Set (ProdZMod N)) (k : ℕ) (x : Fin d → ℤ) :
    x ∈ liftedSet N P_G k ↔ ∃ p ∈ discreteBoxLift N P_G, ∃ t ∈ periodGrid N k, x = p + t := by
  constructor
  · rintro ⟨hbox, hmem⟩
    refine ⟨boxSection N (projZMod N x), ⟨projZMod N x, hmem, rfl⟩,
      x - boxSection N (projZMod N x), fun j ↦ ?_, (add_sub_cancel _ _).symm⟩
    have hNj : 0 < N j := Nat.pos_of_ne_zero (NeZero.ne (N j))
    set n : ℕ := (x j).toNat; have hn_eq : (n : ℤ) = x j := Int.toNat_of_nonneg (hbox j).1
    have hn_lt : n < k * N j := by exact_mod_cast hn_eq.symm ▸ (hbox j).2
    refine ⟨n / N j, (Nat.div_lt_iff_lt_mul hNj).mpr hn_lt, ?_⟩
    rw [Pi.sub_apply, boxSection_apply, projZMod_apply, ← hn_eq, Int.cast_natCast, ZMod.val_natCast]
    have hdiv : ((n / N j * N j : ℕ) : ℤ) + ((n % N j : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod n (N j))
    linarith
  · rintro ⟨_, ⟨g, hg, rfl⟩, t, ht, rfl⟩
    refine ⟨fun j ↦ ?_, by
      rwa [map_add, projZMod_boxSection, projZMod_eq_zero_of_mem_periodGrid N ht, add_zero]⟩
    rcases ht j with ⟨r, hrk, htj⟩; have hb := boxSection_mem_box N g j
    have hmulZ : (((r + 1) * N j : ℕ) : ℤ) ≤ ((k * N j : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right (N j) hrk)
    have hrN_nn : (0 : ℤ) ≤ (r : ℤ) * (N j : ℤ) :=
      mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg (N j))
    rw [Pi.add_apply, htj]; push_cast at hmulZ ⊢; exact ⟨by linarith, by linarith⟩

/-- Explicit `Finset` realization of `liftedSet N P_G k`. -/
noncomputable def liftedFinset (P_G : Set (ProdZMod N)) (k : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact ((Set.toFinite P_G).toFinset ×ˢ (Finset.univ : Finset (Fin d → Fin k))).image
    fun gm ↦ boxSection N gm.1 + gridVec N gm.2

theorem liftedFinset_pair_injective (k : ℕ) :
    Function.Injective (fun gm : ProdZMod N × (Fin d → Fin k) ↦
      boxSection N gm.1 + gridVec N gm.2) := by
  intro ⟨g₁, m₁⟩ ⟨g₂, m₂⟩ h
  have hproj := congr_arg (projZMod N) h
  simp only [map_add, projZMod_boxSection, projZMod_gridVec, add_zero] at hproj; subst hproj
  refine Prod.ext rfl (funext fun j ↦ Fin.ext ?_)
  have hj := congr_fun (add_left_cancel h) j; simp only [gridVec_apply, Nat.cast_inj] at hj
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne (N j))) hj

theorem coe_liftedFinset (P_G : Set (ProdZMod N)) (k : ℕ) :
    (liftedFinset N P_G k : Set (Fin d → ℤ)) = liftedSet N P_G k := by
  classical
  ext x; rw [Finset.mem_coe, liftedFinset, Finset.mem_image, liftedSet_eq_add]
  refine ⟨fun ⟨⟨g, m⟩, hgm, hx⟩ ↦ ?_, fun ⟨_, ⟨g, hg, rfl⟩, t, ht, hx⟩ ↦ ?_⟩
  · rw [Finset.mem_product, Set.Finite.mem_toFinset] at hgm
    exact ⟨boxSection N g, ⟨g, hgm.1, rfl⟩, gridVec N m, gridVec_mem_periodGrid N m, hx.symm⟩
  · choose r hrk hrt using ht
    exact ⟨(g, fun j ↦ ⟨r j, hrk j⟩), by simp [hg],
      hx.symm ▸ congr_arg _ (funext fun j ↦ (hrt j).symm)⟩

theorem finite_liftedSet (P_G : Set (ProdZMod N)) (k : ℕ) : (liftedSet N P_G k).Finite := by
  rw [← coe_liftedFinset]; exact Finset.finite_toSet _

theorem card_liftedFinset (P_G : Set (ProdZMod N)) (k : ℕ) :
    (liftedFinset N P_G k).card = k ^ d * P_G.ncard := by
  classical
  rw [liftedFinset, Finset.card_image_of_injective _ (liftedFinset_pair_injective N k),
    Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← Set.ncard_eq_toFinset_card P_G (Set.toFinite P_G), mul_comm]

theorem ncard_liftedSet (P_G : Set (ProdZMod N)) (k : ℕ) :
    (liftedSet N P_G k).ncard = k ^ d * P_G.ncard := by
  rw [← coe_liftedFinset, Set.ncard_coe_finset, card_liftedFinset]

theorem sum_liftedFinset {β : Type*} [AddCommMonoid β] (P_G : Set (ProdZMod N)) (k : ℕ)
    (f : (Fin d → ℤ) → β) :
    ∑ q ∈ liftedFinset N P_G k, f q =
      ∑ g ∈ (Set.toFinite P_G).toFinset,
        ∑ m : Fin d → Fin k, f (boxSection N g + gridVec N m) := by
  classical
  rw [liftedFinset, Finset.sum_image (fun a _ b _ h ↦ liftedFinset_pair_injective N k h),
    Finset.sum_product]

end ProdZModBasic

/-! ### 3. Tiling, Spectrality, Weak Tiling, and PD-Tiling in $\mathbb{Z}^d$ -/

section DiscreteZ

variable {d : ℕ}

/-- A subset $Q \subseteq \mathbb{Z}^d$ tiles $\mathbb{Z}^d$ by translates $\Lambda$. -/
def IsTileWithZ (Q Λ : Set (Fin d → ℤ)) : Prop :=
  Q.Nonempty ∧ ∀ x : Fin d → ℤ, ∃! m : Fin d → ℤ, m ∈ Λ ∧ x - m ∈ Q

@[simp] theorem isTileWithZ_iff (Q Λ : Set (Fin d → ℤ)) :
    IsTileWithZ Q Λ ↔ Q.Nonempty ∧ ∀ x : Fin d → ℤ, ∃! m : Fin d → ℤ, m ∈ Λ ∧ x - m ∈ Q := by rfl

/-- A subset $Q \subseteq \mathbb{Z}^d$ is a translational tile of $\mathbb{Z}^d$. -/
def IsTileZ (Q : Set (Fin d → ℤ)) : Prop := ∃ Λ : Set (Fin d → ℤ), IsTileWithZ Q Λ
@[simp] theorem isTileZ_iff (Q : Set (Fin d → ℤ)) : IsTileZ Q ↔ ∃ Λ, IsTileWithZ Q Λ := by rfl

/-- Plane wave $e^{2\pi i \langle x, \xi \rangle}$ on $\mathbb{Z}^d$. -/
noncomputable def expZ (ξ : Fin d → ℝ) (x : Fin d → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, (x j : ℝ) * ξ j : ℝ) : ℂ))
theorem expZ_def (ξ : Fin d → ℝ) :
    expZ ξ = fun x ↦
      Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, (x j : ℝ) * ξ j : ℝ) : ℂ)) := by rfl
@[simp] theorem expZ_apply (ξ : Fin d → ℝ) (x : Fin d → ℤ) :
    expZ ξ x =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, (x j : ℝ) * ξ j : ℝ) : ℂ)) := by rfl

theorem expZ_add_right (ξ : Fin d → ℝ) (x y : Fin d → ℤ) :
    expZ ξ (x + y) = expZ ξ x * expZ ξ y := by
  simp only [expZ_apply, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem expZ_add_int (ξ : Fin d → ℝ) (m x : Fin d → ℤ) :
    expZ (ξ + fun j ↦ (m j : ℝ)) x = expZ ξ x := by
  have hpi :
      (∑ j : Fin d, (x j : ℝ) * (ξ + fun j ↦ (m j : ℝ)) j) =
        (∑ j : Fin d, (x j : ℝ) * ξ j) + ((∑ j : Fin d, x j * m j : ℤ) : ℝ) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul]
  rw [expZ_apply, expZ_apply, hpi, Complex.ofReal_add, mul_add, Complex.exp_add,
    Complex.ofReal_intCast,
    show 2 * Real.pi * Complex.I * ((∑ j : Fin d, x j * m j : ℤ) : ℂ) =
      ((∑ j : Fin d, x j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Discrete Fourier transform $\hat{1}_Q(\xi) = \sum_{x \in Q} e^{2\pi i \langle x, \xi \rangle}$
of a finite subset $Q \subset \mathbb{Z}^d$. -/
noncomputable def fourierFinsetZ (Q : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ) : ℂ :=
  ∑ x ∈ Q, expZ ξ x
theorem fourierFinsetZ_def (Q : Finset (Fin d → ℤ)) :
    fourierFinsetZ Q = fun ξ ↦ ∑ x ∈ Q, expZ ξ x := by rfl
@[simp] theorem fourierFinsetZ_apply (Q : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ) :
    fourierFinsetZ Q ξ = ∑ x ∈ Q, expZ ξ x := by rfl

theorem fourierFinsetZ_add_int (Q : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ) (m : Fin d → ℤ) :
    fourierFinsetZ Q (ξ + fun j ↦ (m j : ℝ)) = fourierFinsetZ Q ξ := by
  simp only [fourierFinsetZ_apply, expZ_add_int]

theorem continuous_fourierFinsetZ (Q : Finset (Fin d → ℤ)) : Continuous (fourierFinsetZ Q) := by
  classical
  have hsum {ι M : Type} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
      (s : Finset ι) {f : ι → (Fin d → ℝ) → M} :
      (∀ i ∈ s, Continuous (f i)) → Continuous fun ξ ↦ ∑ i ∈ s, f i ξ :=
    Finset.induction_on s (fun _ ↦ by simpa using continuous_const) fun a s ha ih hf ↦ by
      have h := (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      convert h using 1; ext ξ; exact Finset.sum_insert ha
  have hfn : fourierFinsetZ Q = fun ξ ↦ ∑ x ∈ Q,
      Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, (x j : ℝ) * ξ j : ℝ) : ℂ)) :=
    funext fun ξ ↦ by simp [fourierFinsetZ_apply, expZ_apply]
  rw [hfn]
  exact hsum Q fun x _ ↦ Complex.continuous_exp.comp <| continuous_const.mul <|
    Complex.continuous_ofReal.comp <| hsum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)

/-- A finite set $S \subset \mathbb{R}^d$ is a spectrum of a finite nonempty set
$Q \subset \mathbb{Z}^d$. -/
def IsSpectrumZ (Q : Set (Fin d → ℤ)) (S : Set (Fin d → ℝ)) : Prop :=
  ∃ Qf : Finset (Fin d → ℤ), (Qf : Set (Fin d → ℤ)) = Q ∧ Qf.Nonempty ∧
    S.Finite ∧ S.ncard = Qf.card ∧ S.Pairwise fun ξ₁ ξ₂ ↦ fourierFinsetZ Qf (ξ₁ - ξ₂) = 0
@[simp] theorem isSpectrumZ_iff (Q : Set (Fin d → ℤ)) (S : Set (Fin d → ℝ)) :
    IsSpectrumZ Q S ↔ ∃ Qf : Finset (Fin d → ℤ), (Qf : Set (Fin d → ℤ)) = Q ∧ Qf.Nonempty ∧
      S.Finite ∧ S.ncard = Qf.card ∧ S.Pairwise fun ξ₁ ξ₂ ↦ fourierFinsetZ Qf (ξ₁ - ξ₂) = 0 := by
  rfl

/-- A finite subset $Q \subset \mathbb{Z}^d$ is spectral in $\mathbb{Z}^d$. -/
def IsSpectralZ (Q : Set (Fin d → ℤ)) : Prop := ∃ S : Set (Fin d → ℝ), IsSpectrumZ Q S
@[simp] theorem isSpectralZ_iff (Q : Set (Fin d → ℤ)) :
    IsSpectralZ Q ↔ ∃ S, IsSpectrumZ Q S := by rfl

/-- A finite subset $Q \subset \mathbb{Z}^d$ weakly tiles $D \subseteq \mathbb{Z}^d$. -/
def WeaklyTilesZ (Q D : Set (Fin d → ℤ)) : Prop :=
  ∃ (Qf : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
    (Qf : Set (Fin d → ℤ)) = Q ∧ (∀ z, 0 ≤ w z) ∧
      ∀ x : Fin d → ℤ, (∑ q ∈ Qf, w (x - q)) = D.indicator (1 : (Fin d → ℤ) → ℝ) x
@[simp] theorem weaklyTilesZ_iff (Q D : Set (Fin d → ℤ)) :
    WeaklyTilesZ Q D ↔ ∃ (Qf : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
      (Qf : Set (Fin d → ℤ)) = Q ∧ (∀ z, 0 ≤ w z) ∧
        ∀ x : Fin d → ℤ, (∑ q ∈ Qf, w (x - q)) = D.indicator (1 : (Fin d → ℤ) → ℝ) x := by rfl

/-- A finite subset $Q \subset \mathbb{Z}^d$ weakly tiles its complement $Q^c$. -/
def WeaklyTilesComplementZ (Q : Set (Fin d → ℤ)) : Prop := WeaklyTilesZ Q Qᶜ
@[simp] theorem weaklyTilesComplementZ_iff (Q : Set (Fin d → ℤ)) :
    WeaklyTilesComplementZ Q ↔ WeaklyTilesZ Q Qᶜ := by rfl

/-- Positive definiteness (Bochner kernel form) of a real-valued function on $\mathbb{Z}^d$. -/
def IsPositiveDefiniteZ (w : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
    0 ≤ (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) * (w (x - y) : ℂ)).re ∧
      (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) * (w (x - y) : ℂ)).im = 0
@[simp] theorem isPositiveDefiniteZ_iff (w : (Fin d → ℤ) → ℝ) :
    IsPositiveDefiniteZ w ↔ ∀ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      0 ≤ (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) * (w (x - y) : ℂ)).re ∧
        (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) * (w (x - y) : ℂ)).im = 0 := by rfl

/-- A positive-definite tiling weight for a finite subset $Q \subset \mathbb{Z}^d$. -/
def IsPdTilingWeightZ (Q : Set (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ z, 0 ≤ w z) ∧ w 0 = 1 ∧
    (∃ Qf : Finset (Fin d → ℤ), (Qf : Set (Fin d → ℤ)) = Q ∧
      ∀ x : Fin d → ℤ, (∑ q ∈ Qf, w (x - q)) = 1) ∧ IsPositiveDefiniteZ w
@[simp] theorem isPdTilingWeightZ_iff (Q : Set (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ) :
    IsPdTilingWeightZ Q w ↔ (∀ z, 0 ≤ w z) ∧ w 0 = 1 ∧
      (∃ Qf : Finset (Fin d → ℤ), (Qf : Set (Fin d → ℤ)) = Q ∧
        ∀ x : Fin d → ℤ, (∑ q ∈ Qf, w (x - q)) = 1) ∧ IsPositiveDefiniteZ w := by rfl

/-- A finite subset $Q \subset \mathbb{Z}^d$ pd-tiles $\mathbb{Z}^d$. -/
def PdTilesZ (Q : Set (Fin d → ℤ)) : Prop := ∃ w : (Fin d → ℤ) → ℝ, IsPdTilingWeightZ Q w
@[simp] theorem pdTilesZ_iff (Q : Set (Fin d → ℤ)) :
    PdTilesZ Q ↔ ∃ w, IsPdTilingWeightZ Q w := by rfl

theorem weaklyTilesComplementZ_of_unit_weight {Q : Set (Fin d → ℤ)}
    {Qf : Finset (Fin d → ℤ)} {w : (Fin d → ℤ) → ℝ} (hQf : (Qf : Set (Fin d → ℤ)) = Q)
    (hw_nonneg : ∀ z, 0 ≤ w z) (hw0 : w 0 = 1)
    (hw_conv : ∀ x : Fin d → ℤ, (∑ q ∈ Qf, w (x - q)) = 1) :
    WeaklyTilesComplementZ Q := by
  classical
  let μ : (Fin d → ℤ) → ℝ := fun z ↦ if z = 0 then 0 else w z
  refine ⟨Qf, μ, hQf, fun z ↦ by by_cases hz : z = 0 <;> simp [μ, hz, hw_nonneg z], fun x ↦ ?_⟩
  have hsplit : (∑ q ∈ Qf, μ (x - q)) + (if x ∈ Qf then (1 : ℝ) else 0) = ∑ q ∈ Qf, w (x - q) := by
    have hterm : ∀ q ∈ Qf, w (x - q) = μ (x - q) + if q = x then 1 else 0 := fun q _ ↦ by
      dsimp [μ]; by_cases hq : q = x
      · subst hq; simp [hw0]
      · simp [hq, sub_ne_zero.mpr (Ne.symm hq)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [hw_conv x] at hsplit
  have hmem : x ∈ Qᶜ ↔ x ∉ Qf := by rw [← hQf]; simp
  by_cases hx : x ∈ Qf
  · simp only [hx, ↓reduceIte] at hsplit
    rw [Set.indicator_of_notMem (by rwa [hmem, not_not])]; linarith
  · simp only [hx, ↓reduceIte] at hsplit
    rw [Set.indicator_of_mem (hmem.mpr hx), Pi.one_apply]; linarith

theorem PdTilesZ.weaklyTilesComplementZ {Q : Set (Fin d → ℤ)} (h : PdTilesZ Q) :
    WeaklyTilesComplementZ Q := by
  rcases h with ⟨w, hw_nn, hw0, ⟨Qf, hQf, hw_conv⟩, _⟩
  exact weaklyTilesComplementZ_of_unit_weight hQf hw_nn hw0 hw_conv

end DiscreteZ

/-! #### 3a. Box-Periodic Weight and Fejér-Tapered Positive-Definite Weight -/

private theorem existsUnique_mod_lt_of_shift {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (u : ℤ) :
    ∃! m : Fin k, (u - ((m : ℕ) * N : ℕ) : ℤ) % ((k * N : ℕ) : ℤ) < (N : ℤ) := by
  set M : ℤ := ((k * N : ℕ) : ℤ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.mul_pos hk hN)
  set r : ℤ := u % M; set rn : ℕ := r.toNat
  have hrn_eq : (rn : ℤ) = r := Int.toNat_of_nonneg (Int.emod_nonneg u hM_pos.ne')
  have hrn_lt : rn < k * N := Nat.cast_lt.mp (by rw [hrn_eq]; exact Int.emod_lt_of_pos u hM_pos)
  set q₀ : ℕ := rn / N; set s₀ : ℕ := rn % N
  have hq₀_lt : q₀ < k := (Nat.div_lt_iff_lt_mul hN).mpr hrn_lt
  have hs₀_lt : s₀ < N := Nat.mod_lt rn hN
  have hdecomp : r = (q₀ : ℤ) * (N : ℤ) + (s₀ : ℤ) := by
    have hZ : ((q₀ * N + s₀ : ℕ) : ℤ) = (rn : ℤ) := by
      exact_mod_cast (by simpa [q₀, s₀, mul_comm] using Nat.div_add_mod rn N)
    rw [hrn_eq] at hZ; push_cast at hZ; exact hZ.symm
  have hmod_eq (n : ℕ) : (u - ((n * N : ℕ) : ℤ)) % M = (r - ((n * N : ℕ) : ℤ)) % M := by
    rw [Int.sub_emod, ← Int.emod_emod u M, ← Int.sub_emod]
  refine ⟨⟨q₀, hq₀_lt⟩, ?_, fun m hm ↦ ?_⟩
  · dsimp only
    rw [hmod_eq q₀, show r - ((q₀ * N : ℕ) : ℤ) = (s₀ : ℤ) by rw [hdecomp]; push_cast; ring,
      Int.emod_eq_of_lt (Nat.cast_nonneg s₀)
        (Nat.cast_lt.mpr (lt_of_lt_of_le hs₀_lt (Nat.le_mul_of_pos_left N hk)))]
    exact Nat.cast_lt.mpr hs₀_lt
  · dsimp only at hm; rw [hmod_eq (m : ℕ)] at hm; by_contra hne
    have hm_lt : (m : ℕ) < k := m.2
    rcases lt_or_gt_of_ne (show (m : ℕ) ≠ q₀ from fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have hdiff : r - ((m : ℕ) * N : ℕ) = (((q₀ - (m : ℕ)) * N + s₀ : ℕ) : ℤ) := by
        rw [hdecomp]; push_cast [Nat.cast_sub hlt.le]; ring
      have hge : N ≤ (q₀ - (m : ℕ)) * N + s₀ :=
        le_trans (by simpa using Nat.mul_le_mul_right N (Nat.sub_pos_of_lt hlt))
          (Nat.le_add_right _ _)
      have hltM : (q₀ - (m : ℕ)) * N + s₀ < k * N :=
        lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right N (Nat.sub_le q₀ m)) s₀)
          (by simpa [q₀, s₀, mul_comm, Nat.div_add_mod] using hrn_lt)
      rw [hdiff, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hltM)] at hm
      exact not_lt_of_ge (Nat.cast_le.mpr hge) hm
    · have hle : (m : ℕ) ≤ k + q₀ := le_trans hm_lt.le (Nat.le_add_right k q₀)
      have hdiff : r - ((m : ℕ) * N : ℕ) + M = (((k + q₀ - (m : ℕ)) * N + s₀ : ℕ) : ℤ) := by
        rw [hdecomp]; dsimp [M]; push_cast [Nat.cast_sub hle]; ring
      have h1 : 1 ≤ k + q₀ - (m : ℕ) :=
        Nat.sub_pos_of_lt (lt_of_lt_of_le hm_lt (Nat.le_add_right k q₀))
      have hge : N ≤ (k + q₀ - (m : ℕ)) * N + s₀ :=
        le_trans (by simpa using Nat.mul_le_mul_right N h1) (Nat.le_add_right _ _)
      have h2 : k + q₀ - (m : ℕ) + 1 ≤ k := by omega
      have hltM : (k + q₀ - (m : ℕ)) * N + s₀ < k * N :=
        lt_of_lt_of_le (Nat.add_lt_add_left hs₀_lt _)
          (by simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right N h2)
      rw [← Int.add_emod_right, hdiff,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hltM)] at hm
      exact not_lt_of_ge (Nat.cast_le.mpr hge) hm

private theorem sum_toFinset_eq_one_of_conv {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} {w_G : ProdZMod N → ℝ}
    (hconv : AddChar.discreteConv (setIndicator P_G) (fun g ↦ (w_G g : ℂ)) =
      setIndicator Set.univ) (u : ProdZMod N) :
    ∑ g ∈ (Set.toFinite P_G).toFinset, w_G (u - g) = 1 := by
  classical
  have hx := congr_fun hconv u; rw [AddChar.discreteConv_apply, setIndicator_univ] at hx
  have hsumC : (∑ g ∈ (Set.toFinite P_G).toFinset, (w_G (u - g) : ℂ)) = 1 := by
    rw [show (Set.toFinite P_G).toFinset = Finset.univ.filter (· ∈ P_G) by ext g; simp,
      Finset.sum_filter, ← hx]
    exact Finset.sum_congr rfl fun g _ ↦ by by_cases hg : g ∈ P_G <;> simp [setIndicator_apply, hg]
  exact_mod_cast hsumC

/-- The periodic box-cut weight $w(k) = w * 1_{k N \mathbb{Z}^d}$. -/
def boxPeriodicWeight {d : ℕ} (N : Fin d → ℕ) (k : ℕ) (w_G : ProdZMod N → ℝ)
    (z : Fin d → ℤ) : ℝ :=
  if ∀ j, z j % ((k * N j : ℕ) : ℤ) < (N j : ℤ) then w_G (projZMod N z) else 0
theorem boxPeriodicWeight_def {d : ℕ} (N : Fin d → ℕ) (k : ℕ) (w_G : ProdZMod N → ℝ) :
    boxPeriodicWeight N k w_G =
      fun z ↦ if ∀ j, z j % ((k * N j : ℕ) : ℤ) < (N j : ℤ) then w_G (projZMod N z) else 0 := by
  rfl
@[simp] theorem boxPeriodicWeight_apply {d : ℕ} (N : Fin d → ℕ) (k : ℕ) (w_G : ProdZMod N → ℝ)
    (z : Fin d → ℤ) :
    boxPeriodicWeight N k w_G z =
      if ∀ j, z j % ((k * N j : ℕ) : ℤ) < (N j : ℤ) then w_G (projZMod N z) else 0 := by rfl
theorem boxPeriodicWeight_nonneg {d : ℕ} {N : Fin d → ℕ} {k : ℕ} {w_G : ProdZMod N → ℝ}
    (hw : ∀ g, 0 ≤ w_G g) (z : Fin d → ℤ) : 0 ≤ boxPeriodicWeight N k w_G z := by
  rw [boxPeriodicWeight_apply]; split_ifs <;> [exact hw _; exact le_rfl]
theorem boxPeriodicWeight_zero {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)] {k : ℕ}
    {w_G : ProdZMod N → ℝ} (hw0 : w_G 0 = 1) : boxPeriodicWeight N k w_G 0 = 1 := by
  rw [boxPeriodicWeight_apply, ite_eq_left_iff.mpr fun h ↦ (h fun j ↦ by
    rw [Pi.zero_apply, Int.zero_emod]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N j)))).elim, map_zero, hw0]
theorem sum_liftedFinset_boxPeriodicWeight {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} {k : ℕ} (hk : 0 < k) {w_G : ProdZMod N → ℝ}
    (hconv : AddChar.discreteConv (setIndicator P_G) (fun g ↦ (w_G g : ℂ)) =
      setIndicator Set.univ) (x : Fin d → ℤ) :
    ∑ q ∈ liftedFinset N P_G k, boxPeriodicWeight N k w_G (x - q) = 1 := by
  rw [sum_liftedFinset]
  have hinner (g : ProdZMod N) :
      (∑ m : Fin d → Fin k, boxPeriodicWeight N k w_G (x - (boxSection N g + gridVec N m))) =
        w_G (projZMod N x - g) := by
    choose m₀ hm₀_sat hm₀_uniq using fun j : Fin d ↦
      existsUnique_mod_lt_of_shift (Nat.pos_of_ne_zero (NeZero.ne (N j))) hk
        (x j - boxSection N g j)
    rw [Finset.sum_eq_single m₀]
    · rw [boxPeriodicWeight_apply, ite_eq_left_iff.mpr (fun h ↦ (h fun j ↦ by
        simpa [Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub] using hm₀_sat j).elim),
        map_sub, map_add, projZMod_boxSection, projZMod_gridVec, add_zero]
    · intro m _ hm_ne
      rw [boxPeriodicWeight_apply, ite_eq_right_iff.mpr fun hcond ↦ (hm_ne (funext fun j ↦
        hm₀_uniq j (m j) (by
          simpa [Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub] using hcond j))).elim]
    · exact fun habs ↦ (habs (Finset.mem_univ m₀)).elim
  simp_rw [hinner]; exact sum_toFinset_eq_one_of_conv hconv (projZMod N x)
theorem weaklyTilesComplementZ_liftedSet_of_pdTilesWeakly {d : ℕ} {N : Fin d → ℕ}
    [∀ j, NeZero (N j)] {P_G : Set (ProdZMod N)} {k : ℕ} (hk : 0 < k)
    (hpd : PdTilesWeakly P_G) : WeaklyTilesComplementZ (liftedSet N P_G k) := by
  rw [pdTilesWeakly_iff] at hpd; rcases hpd with ⟨w_G, hw⟩
  rw [isPdTilingWeight_iff] at hw; rcases hw with ⟨hw_nn, hw0, hconv, _⟩
  exact weaklyTilesComplementZ_of_unit_weight (coe_liftedFinset N P_G k)
    (boxPeriodicWeight_nonneg hw_nn) (boxPeriodicWeight_zero hw0)
    (sum_liftedFinset_boxPeriodicWeight hk hconv)
/-- Concrete counterexample showing that `boxPeriodicWeight` ($w * 1_{k N \mathbb{Z}^d}$) is not
positive definite for $k = 2$, $d = 1$, $N = (2)$, and $w_G \equiv 1$ on $\mathbb{Z}_2$ (since
$w(1) = 1 \ne 0 = w(-1)$ violates Hermitian symmetry). -/
theorem not_isPositiveDefiniteZ_boxPeriodicWeight_two :
    ¬ IsPositiveDefiniteZ
      (boxPeriodicWeight (![2] : Fin 1 → ℕ) 2 (fun _ : ProdZMod ![2] ↦ (1 : ℝ))) := by
  intro hpd
  let e0 : Fin 1 → ℤ := fun _ ↦ 0; let e1 : Fin 1 → ℤ := fun _ ↦ 1
  have him := (hpd {e0, e1} (fun x ↦ if x = e0 then 1 else Complex.I)).2
  have hne : e0 ≠ e1 := fun h ↦ by have := congr_fun h 0; norm_num [e0, e1] at this
  have hval1 (z : Fin 1 → ℤ) (hz : z 0 % 4 < 2) :
      boxPeriodicWeight (![2] : Fin 1 → ℕ) 2 (fun _ ↦ (1 : ℝ)) z = 1 := by
    rw [boxPeriodicWeight_apply, ite_eq_left_iff.mpr]
    exact fun h ↦ (h fun j ↦ by fin_cases j; simpa using hz).elim
  have h00 := hval1 (e0 - e0) (by norm_num [e0])
  have h11 := hval1 (e1 - e1) (by norm_num [e1])
  have h10 := hval1 (e1 - e0) (by norm_num [e0, e1])
  have h01 : boxPeriodicWeight (![2] : Fin 1 → ℕ) 2 (fun _ ↦ (1 : ℝ)) (e0 - e1) = 0 := by
    rw [boxPeriodicWeight_apply, ite_eq_right_iff.mpr]
    exact fun h ↦ by have h0 := h 0; norm_num [e0, e1] at h0
  simp only [Finset.sum_pair hne, ↓reduceIte, hne.symm, h00, h11, h10, h01, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.star_def, Complex.conj_I, mul_one, one_mul, mul_zero, add_zero,
    Complex.add_im] at him
  norm_num at him

/-- 1D periodic Fejér tent kernel on $\mathbb{Z}$ with period $k N$:
$\Lambda_{N, k}(z) = \frac{1}{N} \sum_{a = 0}^{N - 1} 1_{[0, N)}((a + z) \bmod kN)$. -/
noncomputable def fejerTent (N k : ℕ) (z : ℤ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N,
    if ((a : ℤ) + z) % ((k * N : ℕ) : ℤ) < (N : ℤ) then (1 : ℝ) else 0
theorem fejerTent_def (N k : ℕ) :
    fejerTent N k = fun z ↦ (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N,
      if ((a : ℤ) + z) % ((k * N : ℕ) : ℤ) < (N : ℤ) then (1 : ℝ) else 0 := by rfl
@[simp] theorem fejerTent_apply (N k : ℕ) (z : ℤ) :
    fejerTent N k z = (N : ℝ)⁻¹ * ∑ a ∈ Finset.range N,
      if ((a : ℤ) + z) % ((k * N : ℕ) : ℤ) < (N : ℤ) then (1 : ℝ) else 0 := by rfl

theorem fejerTent_nonneg (N k : ℕ) (z : ℤ) : 0 ≤ fejerTent N k z := by
  rw [fejerTent_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun a _ ↦ by split_ifs <;> norm_num)

theorem fejerTent_zero {N k : ℕ} (hN : 0 < N) (hk : 0 < k) : fejerTent N k 0 = 1 := by
  rw [fejerTent_apply]
  have hterm (a : ℕ) (ha : a ∈ Finset.range N) :
      (if ((a : ℤ) + 0) % ((k * N : ℕ) : ℤ) < (N : ℤ) then (1 : ℝ) else 0) = 1 := by
    have haN : a < N := Finset.mem_range.mp ha
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg a)
      (Nat.cast_lt.mpr (lt_of_lt_of_le haN (Nat.le_mul_of_pos_left N hk)))]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Nat.cast_lt.mpr haN)).elim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

theorem sum_fejerTent_shifts {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (u : ℤ) :
    ∑ m : Fin k, fejerTent N k (u - ((m : ℕ) * N : ℕ)) = 1 := by
  simp_rw [fejerTent_apply]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (a : ℕ) :
      (∑ m : Fin k, if ((a : ℤ) + (u - ((m : ℕ) * N : ℕ))) % ((k * N : ℕ) : ℤ) < (N : ℤ)
        then (1 : ℝ) else 0) = 1 := by
    rcases existsUnique_mod_lt_of_shift hN hk ((a : ℤ) + u) with ⟨m₀, hm₀, hm₀_uniq⟩
    rw [Finset.sum_eq_single m₀]
    · exact ite_eq_left_iff.mpr fun h ↦ (h (by simpa [add_sub_assoc] using hm₀)).elim
    · exact fun m _ hne ↦ ite_eq_right_iff.mpr fun hlt ↦
        (hne (hm₀_uniq m (by simpa [add_sub_assoc] using hlt))).elim
    · exact fun habs ↦ (habs (Finset.mem_univ m₀)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

private theorem fejerTent_eq_gram {N k : ℕ} (hN : 0 < N) (hk : 0 < k) [NeZero (k * N)] (u v : ℤ) :
    (fejerTent N k (u - v) : ℂ) =
      (N : ℂ)⁻¹ * ∑ b : ZMod (k * N),
        (if (b - (u : ZMod (k * N))).val < N then (1 : ℂ) else 0) *
          star (if (b - (v : ZMod (k * N))).val < N then (1 : ℂ) else 0) := by
  let ind : ZMod (k * N) → ℂ := fun a ↦ if a.val < N then 1 else 0
  have hM_pos : (0 : ℤ) < ((k * N : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.mul_pos hk hN)
  have hval_eq (z : ℤ) : ((z : ZMod (k * N)).val : ℤ) = z % ((k * N : ℕ) : ℤ) := by
    set r := z % ((k * N : ℕ) : ℤ); have hr0 : 0 ≤ r := Int.emod_nonneg z hM_pos.ne'
    have hcast : (z : ZMod (k * N)) = ((r.toNat : ℕ) : ZMod (k * N)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hr0, ZMod.intCast_eq_intCast_iff]
      exact Int.modEq_iff_dvd.mpr ⟨-(z / ((k * N : ℕ) : ℤ)), by
        have := Int.mul_ediv_add_emod z ((k * N : ℕ) : ℤ); linarith⟩
    have hrn_lt : r.toNat < k * N :=
      Nat.cast_lt.mp (by rw [Int.toNat_of_nonneg hr0]; exact Int.emod_lt_of_pos z hM_pos)
    rw [hcast, ZMod.val_natCast_of_lt hrn_lt, Int.toNat_of_nonneg hr0]
  rw [fejerTent_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]; congr 1
  change _ = ∑ b : ZMod (k * N), ind (b - (u : ZMod (k * N))) * star (ind (b - (v : ZMod (k * N))))
  rw [Fintype.sum_equiv (Equiv.subRight (u : ZMod (k * N))) _
    (fun c ↦ ind c * ind (c + ((u - v : ℤ) : ZMod (k * N)))) fun b ↦ by
      simp only [Equiv.subRight_apply, Int.cast_sub, ind]
      rw [show b - (v : ZMod (k * N)) =
        b - (u : ZMod (k * N)) + ((u : ZMod (k * N)) - (v : ZMod (k * N))) by abel]
      split_ifs <;> simp]
  have hfilt :
      (∑ c : ZMod (k * N), ind c * ind (c + ((u - v : ℤ) : ZMod (k * N)))) =
        ∑ c ∈ (Finset.range N).image (Nat.cast : ℕ → ZMod (k * N)),
          ind (c + ((u - v : ℤ) : ZMod (k * N))) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩; have haN := Finset.mem_range.mp ha
      simp [ind, ZMod.val_natCast_of_lt (lt_of_lt_of_le haN (Nat.le_mul_of_pos_left N hk)), haN]
    · intro c _ hc
      have hge : ¬ c.val < N := fun hlt ↦
        hc (Finset.mem_image.mpr ⟨c.val, Finset.mem_range.mpr hlt, ZMod.natCast_zmod_val c⟩)
      simp [ind, hge]
  rw [hfilt, Finset.sum_image]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : (((a : ℤ) + (u - v) : ℤ) : ZMod (k * N)).val < N ↔
        ((a : ℤ) + (u - v)) % ((k : ℤ) * (N : ℤ)) < (N : ℤ) := by
      rw [← Nat.cast_lt (α := ℤ), hval_eq, Nat.cast_mul]
    dsimp [ind]
    rw [show (a : ZMod (k * N)) + ((u - v : ℤ) : ZMod (k * N)) =
      (((a : ℤ) + (u - v) : ℤ) : ZMod (k * N)) by push_cast; rfl]
    by_cases h : ((a : ℤ) + (u - v)) % ((k : ℤ) * (N : ℤ)) < (N : ℤ)
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mpr h)).elim, Complex.ofReal_one]
    · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim,
        ite_eq_right_iff.mpr fun hp ↦ (mt hiff.mp h hp).elim, Complex.ofReal_zero]
  · intro a₁ ha₁ a₂ ha₂ heq; have hv := congr_arg ZMod.val heq
    have h1 := lt_of_lt_of_le (Finset.mem_range.mp ha₁) (Nat.le_mul_of_pos_left _ hk)
    have h2 := lt_of_lt_of_le (Finset.mem_range.mp ha₂) (Nat.le_mul_of_pos_left _ hk)
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv

/-- The Fejér-tapered periodic weight $w_{\mathrm{pd}}(k)(z) = w_G(\mathrm{proj}(z))
\prod_{j < d} \Lambda_{N_j, k}(z_j)$, genuinely positive definite and satisfying
$1_{P(k)} * w_{\mathrm{pd}}(k) = 1_{\mathbb{Z}^d}$. -/
noncomputable def fejerPeriodicWeight {d : ℕ} (N : Fin d → ℕ) (k : ℕ)
    (w_G : ProdZMod N → ℝ) (z : Fin d → ℤ) : ℝ :=
  w_G (projZMod N z) * ∏ j : Fin d, fejerTent (N j) k (z j)
theorem fejerPeriodicWeight_def {d : ℕ} (N : Fin d → ℕ) (k : ℕ) (w_G : ProdZMod N → ℝ) :
    fejerPeriodicWeight N k w_G =
      fun z ↦ w_G (projZMod N z) * ∏ j : Fin d, fejerTent (N j) k (z j) := by rfl
@[simp] theorem fejerPeriodicWeight_apply {d : ℕ} (N : Fin d → ℕ) (k : ℕ) (w_G : ProdZMod N → ℝ)
    (z : Fin d → ℤ) :
    fejerPeriodicWeight N k w_G z =
      w_G (projZMod N z) * ∏ j : Fin d, fejerTent (N j) k (z j) := by rfl

theorem fejerPeriodicWeight_nonneg {d : ℕ} {N : Fin d → ℕ} {k : ℕ} {w_G : ProdZMod N → ℝ}
    (hw : ∀ g, 0 ≤ w_G g) (z : Fin d → ℤ) : 0 ≤ fejerPeriodicWeight N k w_G z :=
  mul_nonneg (hw _) (Finset.prod_nonneg fun j _ ↦ fejerTent_nonneg (N j) k (z j))

theorem fejerPeriodicWeight_zero {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)] {k : ℕ}
    (hk : 0 < k) {w_G : ProdZMod N → ℝ} (hw0 : w_G 0 = 1) :
    fejerPeriodicWeight N k w_G 0 = 1 := by
  rw [fejerPeriodicWeight_apply, map_zero, hw0, one_mul]
  exact Finset.prod_eq_one fun j _ ↦ fejerTent_zero (Nat.pos_of_ne_zero (NeZero.ne (N j))) hk

theorem sum_liftedFinset_fejerPeriodicWeight {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} {k : ℕ} (hk : 0 < k) {w_G : ProdZMod N → ℝ}
    (hconv : AddChar.discreteConv (setIndicator P_G) (fun g ↦ (w_G g : ℂ)) =
      setIndicator Set.univ) (x : Fin d → ℤ) :
    ∑ q ∈ liftedFinset N P_G k, fejerPeriodicWeight N k w_G (x - q) = 1 := by
  rw [sum_liftedFinset]
  have hinner (g : ProdZMod N) :
      (∑ m : Fin d → Fin k, fejerPeriodicWeight N k w_G (x - (boxSection N g + gridVec N m))) =
        w_G (projZMod N x - g) := by
    let f : Fin d → Fin k → ℝ :=
      fun j m ↦ fejerTent (N j) k ((x j - boxSection N g j) - ((m : ℕ) * N j : ℕ))
    have hterm (m : Fin d → Fin k) :
        fejerPeriodicWeight N k w_G (x - (boxSection N g + gridVec N m)) =
          w_G (projZMod N x - g) * ∏ j : Fin d, f j (m j) := by
      rw [fejerPeriodicWeight_apply, map_sub, map_add, projZMod_boxSection,
        projZMod_gridVec, add_zero]
      exact congr_arg _ (Finset.prod_congr rfl fun j _ ↦ by
        simp [f, Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub])
    simp_rw [hterm, ← Finset.mul_sum]
    rw [(Fintype.prod_sum f).symm, Finset.prod_eq_one fun j _ ↦
      sum_fejerTent_shifts (Nat.pos_of_ne_zero (NeZero.ne (N j))) hk _, mul_one]
  simp_rw [hinner]; exact sum_toFinset_eq_one_of_conv hconv (projZMod N x)

private theorem sum_gram_nonneg {ι α : Type*} [Fintype ι] (F : Finset α) (c : α → ℂ)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ψ : ι → α → ℂ) :
    0 ≤ (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) *
          ∑ i : ι, (μ i : ℂ) * (ψ i x * star (ψ i y))).re ∧
      (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) *
          ∑ i : ι, (μ i : ℂ) * (ψ i x * star (ψ i y))).im = 0 := by
  have hnorm (i : ι) : ((‖∑ x ∈ F, c x * ψ i x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ F, ∑ y ∈ F, c x * star (c y) * (ψ i x * star (ψ i y)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [star_mul']; ring
  have hq : (∑ x ∈ F, ∑ y ∈ F, c x * star (c y) * ∑ i : ι, (μ i : ℂ) * (ψ i x * star (ψ i y))) =
      ((∑ i : ι, μ i * ‖∑ x ∈ F, c x * ψ i x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, hnorm]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (sq_nonneg _), rfl⟩

theorem isPositiveDefiniteZ_fejerPeriodicWeight {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {k : ℕ} (hk : 0 < k) {w_G : ProdZMod N → ℝ}
    (hft : ∀ γ : AddChar (ProdZMod N) ℂ,
      0 ≤ (fourierTransform (fun g ↦ (w_G g : ℂ)) γ).re ∧
        (fourierTransform (fun g ↦ (w_G g : ℂ)) γ).im = 0) :
    IsPositiveDefiniteZ (fejerPeriodicWeight N k w_G) := by
  classical
  have (j : Fin d) : NeZero (k * N j) :=
    ⟨(Nat.mul_pos hk (Nat.pos_of_ne_zero (NeZero.ne (N j)))).ne'⟩
  let dftRe : AddChar (ProdZMod N) ℂ → ℝ := fun χ ↦ (AddChar.dft (fun g ↦ (w_G g : ℂ)) χ).re
  have hdft_eq (χ : AddChar (ProdZMod N) ℂ) :
      AddChar.dft (fun g ↦ (w_G g : ℂ)) χ = (dftRe χ : ℂ) := by
    have h := hft (-χ); rw [← dft_eq_fourierTransform_neg] at h
    exact Complex.ext rfl (by simpa using h.2)
  have hdft_nn (χ : AddChar (ProdZMod N) ℂ) : 0 ≤ dftRe χ := by
    have h := hft (-χ); rw [← dft_eq_fourierTransform_neg] at h; exact h.1
  have hw_inv (x y : Fin d → ℤ) :
      (w_G (projZMod N (x - y)) : ℂ) =
        (Fintype.card (ProdZMod N) : ℂ)⁻¹ * ∑ χ : AddChar (ProdZMod N) ℂ,
          (dftRe χ : ℂ) * χ (projZMod N x) * star (χ (projZMod N y)) := by
    have hinv := AddChar.dftInv_dft_apply (fun g ↦ (w_G g : ℂ)) (projZMod N (x - y))
    rw [AddChar.dftInv_apply, smul_eq_mul] at hinv; rw [← hinv]; congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [smul_eq_mul, hdft_eq χ, map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]; ring
  let indBox (j : Fin d) (a : ZMod (k * N j)) : ℂ := if a.val < N j then 1 else 0
  let Φ (p : AddChar (ProdZMod N) ℂ × (∀ j : Fin d, ZMod (k * N j))) (x : Fin d → ℤ) : ℂ :=
    p.1 (projZMod N x) * ∏ j : Fin d, indBox j (p.2 j - (x j : ZMod (k * N j)))
  set scale : ℝ := (Fintype.card (ProdZMod N) : ℝ)⁻¹ * ∏ j : Fin d, (N j : ℝ)⁻¹
  let μ (p : AddChar (ProdZMod N) ℂ × (∀ j : Fin d, ZMod (k * N j))) : ℝ := scale * dftRe p.1
  have hW_kernel (x y : Fin d → ℤ) :
      (fejerPeriodicWeight N k w_G (x - y) : ℂ) =
        ∑ p : AddChar (ProdZMod N) ℂ × (∀ j : Fin d, ZMod (k * N j)),
          (μ p : ℂ) * (Φ p x * star (Φ p y)) := by
    rw [fejerPeriodicWeight_apply, Complex.ofReal_mul, Complex.ofReal_prod, hw_inv,
      Fintype.sum_prod_type]
    simp_rw [show ∀ j : Fin d, (fejerTent (N j) k ((x - y) j) : ℂ) =
      (N j : ℂ)⁻¹ * ∑ b : ZMod (k * N j),
        indBox j (b - (x j : ZMod (k * N j))) * star (indBox j (b - (y j : ZMod (k * N j)))) from
      fun j ↦ fejerTent_eq_gram (Nat.pos_of_ne_zero (NeZero.ne (N j))) hk (x j) (y j),
      Finset.prod_mul_distrib, Fintype.prod_sum]
    rw [mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [μ, Φ, scale]; push_cast
    rw [Finset.prod_mul_distrib, map_mul (starRingEnd ℂ), map_prod (starRingEnd ℂ)]; ring
  intro F c
  simp_rw [hW_kernel]
  exact sum_gram_nonneg F c μ (fun p ↦ mul_nonneg (by positivity) (hdft_nn p.1)) Φ

theorem isPdTilingWeightZ_fejerPeriodicWeight {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} {k : ℕ} (hk : 0 < k) {w_G : ProdZMod N → ℝ}
    (hw : IsPdTilingWeight P_G w_G) :
    IsPdTilingWeightZ (liftedSet N P_G k) (fejerPeriodicWeight N k w_G) := by
  rw [isPdTilingWeight_iff] at hw; rcases hw with ⟨hw_nn, hw0, hconv, hft⟩
  exact ⟨fejerPeriodicWeight_nonneg hw_nn, fejerPeriodicWeight_zero hk hw0,
    ⟨liftedFinset N P_G k, coe_liftedFinset N P_G k,
      sum_liftedFinset_fejerPeriodicWeight hk hconv⟩,
    isPositiveDefiniteZ_fejerPeriodicWeight hk hft⟩

theorem pdTilesZ_liftedSet_of_pdTilesWeakly {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} {k : ℕ} (hk : 0 < k) (hpd : PdTilesWeakly P_G) :
    PdTilesZ (liftedSet N P_G k) := by
  rw [pdTilesWeakly_iff] at hpd; rcases hpd with ⟨w_G, hw⟩
  exact ⟨fejerPeriodicWeight N k w_G, isPdTilingWeightZ_fejerPeriodicWeight hk hw⟩

/-! ### 4. Elementary Proofs of the `[tao]` and `[tnos]` Discrete Lifting Theorems -/

private theorem nat_pow_sub_le (d : ℕ) {a b : ℕ} (hba : b ≤ a) :
    a ^ d - b ^ d ≤ (a - b) * d * a ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : b * b ^ (m + 1) ≤ b * a ^ (m + 1) :=
        Nat.mul_le_mul_left b (Nat.pow_le_pow_left hba _)
      have h2 : b * a ^ (m + 1) ≤ a * a ^ (m + 1) := Nat.mul_le_mul_right _ hba
      have hsplit : a ^ (m + 2) - b ^ (m + 2) =
          (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1)) := by
        rw [show a ^ (m + 2) = a * a ^ (m + 1) by ring,
          show b ^ (m + 2) = b * b ^ (m + 1) by ring, Nat.sub_mul, Nat.mul_sub]; omega
      rw [hsplit]
      have hstep : b * (a ^ (m + 1) - b ^ (m + 1)) ≤ (a - b) * (m + 1) * a ^ (m + 1) :=
        le_trans (Nat.mul_le_mul hba ih) (by rw [show a * ((a - b) * (m + 1) * a ^ m) =
          (a - b) * (m + 1) * a ^ (m + 1) by ring])
      exact le_trans (Nat.add_le_add_left hstep _) (by rw [show (a - b) * a ^ (m + 1) +
        (a - b) * (m + 1) * a ^ (m + 1) = (a - b) * (m + 2) * a ^ (m + 1) by ring])

private theorem nat_pow_sub_mul_lt {d a b c n : ℕ} (hba : b ≤ a) (ha : a ≤ 2 * n)
    (hn : 0 < n) (hc : c * (a - b) * (d + 1) * 2 ^ d < n) :
    c * (a ^ (d + 1) - b ^ (d + 1)) < n ^ (d + 1) := by
  have h1 : a ^ (d + 1) - b ^ (d + 1) ≤ (a - b) * (d + 1) * (2 * n) ^ d :=
    le_trans (nat_pow_sub_le (d + 1) hba) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha d))
  calc c * (a ^ (d + 1) - b ^ (d + 1))
      ≤ (c * (a - b) * (d + 1) * 2 ^ d) * n ^ d := by
        simpa [mul_pow, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left c h1
    _ < n * n ^ d := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hn)
    _ = n ^ (d + 1) := by ring

private theorem exists_box_params (d C pcard : ℕ) (hp : 0 < pcard) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ M : ℕ, 0 < M ∧
        (M + 2 * k) ^ d * (C * ((k + 1) ^ d - (k - 1) ^ d)) < M ^ d * (pcard * k ^ d) := by
  refine ⟨max 2 (C * 2 * d * 2 ^ d + 1), le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk_big : C * 2 * d * 2 ^ d < k :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hk)
  have hA_lt_B : C * ((k + 1) ^ d - (k - 1) ^ d) < pcard * k ^ d := by
    cases d with
    | zero => simpa using hp
    | succ d' =>
      have hpow2 : 2 ^ d' ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d')
      have hc : C * (k + 1 - (k - 1)) * (d' + 1) * 2 ^ d' < k := by
        rw [show k + 1 - (k - 1) = 2 by omega]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow2) hk_big
      have hlt := nat_pow_sub_mul_lt (d := d') (a := k + 1) (b := k - 1) (c := C) (n := k)
        (by omega) (by omega) (by omega) hc
      exact lt_of_lt_of_le hlt (by simpa using Nat.mul_le_mul_right (k ^ (d' + 1)) hp)
  set A : ℕ := C * ((k + 1) ^ d - (k - 1) ^ d); set B : ℕ := pcard * k ^ d
  let M : ℕ := max (2 * k) (A * (2 * k) * d * 2 ^ d + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) (le_max_left _ _)
  refine ⟨M, hM_pos, ?_⟩
  cases d with
  | zero => simpa using hA_lt_B
  | succ d' =>
    have hM_ge : 2 * k ≤ M := le_max_left _ _
    have hM_big : A * (2 * k) * (d' + 1) * 2 ^ (d' + 1) < M :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hpow2 : 2 ^ d' ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d')
    have hcM : A * (M + 2 * k - M) * (d' + 1) * 2 ^ d' < M := by
      rw [Nat.add_sub_cancel_left]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow2) hM_big
    have hmul_lt : ((M + 2 * k) ^ (d' + 1) - M ^ (d' + 1)) * A < M ^ (d' + 1) := by
      rw [mul_comm]
      exact nat_pow_sub_mul_lt (d := d') (a := M + 2 * k) (b := M) (c := A) (n := M)
        (Nat.le_add_right M _) (by omega) hM_pos hcM
    rw [show (M + 2 * k) ^ (d' + 1) * A =
          M ^ (d' + 1) * A + ((M + 2 * k) ^ (d' + 1) - M ^ (d' + 1)) * A by
        rw [Nat.sub_mul, Nat.add_sub_of_le (Nat.mul_le_mul_right A
          (Nat.pow_le_pow_left (Nat.le_add_right M _) _))]]
    calc _ < M ^ (d' + 1) * A + M ^ (d' + 1) := Nat.add_lt_add_left hmul_lt _
      _ = M ^ (d' + 1) * (A + 1) := by ring
      _ ≤ M ^ (d' + 1) * B := Nat.mul_le_mul_left _ hA_lt_B

private theorem card_bad_blocks_le {d : ℕ} (N : Fin d → ℕ) [∀ j, NeZero (N j)]
    {k M : ℕ} (hk : 1 ≤ k) (m : Fin d → ℤ) (S : Finset (Fin d → Fin M))
    (hS : ∀ g ∈ S,
      (∃ x : Fin d → ℤ,
        (∀ j, (((g j : ℕ) * N j : ℕ) : ℤ) ≤ x j ∧ x j < ((((g j : ℕ) + 1) * N j : ℕ) : ℤ)) ∧
        ∀ j, 0 ≤ x j - m j ∧ x j - m j < ((k * N j : ℕ) : ℤ)) ∧
      (∃ x : Fin d → ℤ,
        (∀ j, (((g j : ℕ) * N j : ℕ) : ℤ) ≤ x j ∧ x j < ((((g j : ℕ) + 1) * N j : ℕ) : ℤ)) ∧
        ¬ ∀ j, 0 ≤ x j - m j ∧ x j - m j < ((k * N j : ℕ) : ℤ))) :
    S.card ≤ (k + 1) ^ d - (k - 1) ^ d := by
  classical
  let hit (j : Fin d) : Finset ℤ := Finset.Ico (m j / (N j : ℤ)) (m j / (N j : ℤ) + (k : ℤ) + 1)
  let inner (j : Fin d) : Finset ℤ := Finset.Ico (m j / (N j : ℤ) + 1) (m j / (N j : ℤ) + (k : ℤ))
  let Hit := Fintype.piFinset hit; let Inner := Fintype.piFinset inner
  have hInner_sub : Inner ⊆ Hit := fun a ha ↦ Fintype.mem_piFinset.mpr fun j ↦ by
    have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha j)
    exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
  let toZ : (Fin d → Fin M) → (Fin d → ℤ) := fun g j ↦ ((g j : ℕ) : ℤ)
  have htoZ_inj : Function.Injective toZ := fun _ _ h ↦ funext fun j ↦
    Fin.ext (Nat.cast_injective (congr_fun h j))
  have hsub : S.image toZ ⊆ Hit \ Inner := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨g, hg, rfl⟩
    rcases hS g hg with ⟨⟨x₁, hx₁, hx₁K⟩, ⟨x₂, hx₂, hx₂K⟩⟩
    have hdiv (j : Fin d) :
        (0 : ℤ) < (N j : ℤ) ∧ (N j : ℤ) * (m j / (N j : ℤ)) + m j % (N j : ℤ) = m j ∧
          0 ≤ m j % (N j : ℤ) ∧ m j % (N j : ℤ) < (N j : ℤ) := by
      have hNj : (0 : ℤ) < (N j : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N j)))
      exact ⟨hNj, Int.mul_ediv_add_emod _ _, Int.emod_nonneg _ hNj.ne', Int.emod_lt_of_pos _ hNj⟩
    rw [Finset.mem_sdiff]
    refine ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Ico.mpr ?_, fun hin ↦ hx₂K fun j ↦ ?_⟩
    · rcases hdiv j with ⟨hNj, hd, hr0, hrlt⟩
      have hx1b := hx₁ j; have hx1k := hx₁K j; push_cast at hx1b hx1k; dsimp [toZ]
      refine ⟨by by_contra hlt; push Not at hlt
                 have hmul := mul_le_mul_of_nonneg_right
                   (show ((g j : ℕ) : ℤ) + 1 ≤ m j / (N j : ℤ) by omega) hNj.le
                 nlinarith,
              by by_contra hge; push Not at hge
                 have := mul_le_mul_of_nonneg_right hge hNj.le; nlinarith⟩
    · rcases hdiv j with ⟨hNj, hd, hr0, hrlt⟩
      have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin j)
      have hx2b := hx₂ j; dsimp [toZ] at hj; push_cast at hx2b ⊢
      have h1 := mul_le_mul_of_nonneg_right hj.1 hNj.le
      have h2 := mul_le_mul_of_nonneg_right
        (show ((g j : ℕ) : ℤ) + 1 ≤ m j / (N j : ℤ) + (k : ℤ) by omega) hNj.le
      exact ⟨by nlinarith, by nlinarith⟩
  have hcard_le := le_trans (by rw [Finset.card_image_of_injective _ htoZ_inj])
    (Finset.card_le_card hsub)
  have hHit : Hit.card = (k + 1) ^ d := by
    rw [Fintype.card_piFinset]; simp [hit, Int.card_Ico,
      show ∀ j : Fin d, m j / (N j : ℤ) + (k : ℤ) + 1 - m j / (N j : ℤ) = ((k + 1 : ℕ) : ℤ)
        from fun j ↦ by push_cast; ring]
  have hInner : Inner.card = (k - 1) ^ d := by
    rw [Fintype.card_piFinset]; simp [inner, Int.card_Ico,
      show ∀ j : Fin d, m j / (N j : ℤ) + (k : ℤ) - (m j / (N j : ℤ) + 1) = ((k - 1 : ℕ) : ℤ)
        from fun j ↦ by push_cast [Nat.cast_sub hk]; ring]
  rwa [Finset.card_sdiff_of_subset hInner_sub, hHit, hInner] at hcard_le

/-- **Non-tiling discrete lift**: if $P_G$ is nonempty and not a tile in `ProdZMod N`, then
`liftedSet N P_G k` is not a tile in $\mathbb{Z}^d$ for all sufficiently large $k$. -/
theorem not_isTileZ_liftedSet_of_not_isTile {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} (hP_ne : P_G.Nonempty) (hnot : ¬ IsTile P_G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → ¬ IsTileZ (liftedSet N P_G k) := by
  classical
  let C := Fintype.card (ProdZMod N); let pcard := P_G.ncard
  rcases exists_box_params d C pcard ((Set.ncard_pos (Set.toFinite P_G)).mpr hP_ne) with
    ⟨K, hK2, hK_spec⟩
  refine ⟨K, le_trans (by norm_num) hK2, fun k hk ⟨Λ, _, hΛ_tile⟩ ↦ ?_⟩
  rcases hK_spec k hk with ⟨M, _, hM_ineq⟩
  set B : ℕ := pcard * k ^ d; let Qf := liftedFinset N P_G k
  have hQf_coe : (Qf : Set (Fin d → ℤ)) = liftedSet N P_G k := coe_liftedFinset N P_G k
  let boxM : Set (Fin d → ℤ) := {x | ∀ j, 0 ≤ x j ∧ x j < ((M * N j : ℕ) : ℤ)}
  let ΛM : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun j : Fin d ↦
      Finset.Ico (-((k * N j : ℕ) : ℤ)) ((M * N j : ℕ) : ℤ)).filter fun m ↦
        m ∈ Λ ∧ ∃ x ∈ boxM, x - m ∈ liftedSet N P_G k
  have hmem_ΛM {m : Fin d → ℤ} (hmΛ : m ∈ Λ) {x : Fin d → ℤ} (hxM : x ∈ boxM)
      (hxm : x - m ∈ liftedSet N P_G k) : m ∈ ΛM :=
    Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Ico.mpr <| by
      have hx := hxM j; have hq := hxm.1 j; rw [Pi.sub_apply] at hq
      exact ⟨by linarith, by linarith⟩, hmΛ, x, hxM, hxm⟩
  let bigBox : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d ↦ Finset.Ico (-((k * N j : ℕ) : ℤ)) (((M + k) * N j : ℕ) : ℤ)
  have hpack : ΛM.card * B ≤ (M + 2 * k) ^ d * C := by
    have hinj : Set.InjOn (fun mq : (Fin d → ℤ) × (Fin d → ℤ) ↦ mq.1 + mq.2)
        ((ΛM ×ˢ Qf : Finset _) : Set _) := by
      rintro ⟨m₁, q₁⟩ h₁ ⟨m₂, q₂⟩ h₂ heq; dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
      rcases hΛ_tile (m₁ + q₁) with ⟨m₀, _, hm₀_uniq⟩
      have he1 : m₁ = m₀ :=
        hm₀_uniq m₁ ⟨(Finset.mem_filter.mp h₁.1).2.1, by simpa [← hQf_coe] using h₁.2⟩
      have he2 : m₂ = m₀ :=
        hm₀_uniq m₂ ⟨(Finset.mem_filter.mp h₂.1).2.1, by rw [heq]; simpa [← hQf_coe] using h₂.2⟩
      have hm_eq := he1.trans he2.symm; subst hm_eq; exact Prod.ext rfl (add_left_cancel heq)
    have hsub : (ΛM ×ˢ Qf).image (fun mq ↦ mq.1 + mq.2) ⊆ bigBox := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨m, q⟩, hmq, rfl⟩
      rw [Finset.mem_product] at hmq
      have hm_box := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hmq.1).1
      have hq_mem : q ∈ liftedSet N P_G k := hQf_coe ▸ hmq.2
      refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Ico.mpr ?_
      have hmj := Finset.mem_Ico.mp (hm_box j); have hqj := hq_mem.1 j
      rw [Pi.add_apply]; push_cast at hmj hqj ⊢; exact ⟨by linarith, by linarith⟩
    have hcard_le : (ΛM ×ˢ Qf).card ≤ bigBox.card :=
      Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub
    rw [Finset.card_product, show Qf.card = B by rw [card_liftedFinset]; ring] at hcard_le
    have hbig_card : bigBox.card = (M + 2 * k) ^ d * C := by
      rw [Fintype.card_piFinset]
      have hc (j : Fin d) :
          (Finset.Ico (-((k * N j : ℕ) : ℤ)) (((M + k) * N j : ℕ) : ℤ)).card =
            (M + 2 * k) * N j := by
        rw [Int.card_Ico, show (((M + k) * N j : ℕ) : ℤ) - -((k * N j : ℕ) : ℤ) =
          (((M + 2 * k) * N j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      simp_rw [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; change (∏ j : Fin d, N j) = Fintype.card (∀ j : Fin d, ZMod (N j))
      rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun j _ ↦ (ZMod.card (N j)).symm
    rwa [hbig_card] at hcard_le
  let block (g : Fin d → Fin M) : Set (Fin d → ℤ) :=
    {x | ∀ j, (((g j : ℕ) * N j : ℕ) : ℤ) ≤ x j ∧ x j < ((((g j : ℕ) + 1) * N j : ℕ) : ℤ)}
  let isBad (m : Fin d → ℤ) (g : Fin d → Fin M) : Prop :=
    (∃ x : Fin d → ℤ, x ∈ block g ∧ ∀ j, 0 ≤ x j - m j ∧ x j - m j < ((k * N j : ℕ) : ℤ)) ∧
    (∃ x : Fin d → ℤ, x ∈ block g ∧ ¬ ∀ j, 0 ≤ x j - m j ∧ x j - m j < ((k * N j : ℕ) : ℤ))
  let badUnion := ΛM.biUnion fun m ↦ Finset.univ.filter fun g : Fin d → Fin M ↦ isBad m g
  have hbad_lt : badUnion.card < Fintype.card (Fin d → Fin M) := by
    have h1 : badUnion.card ≤ ΛM.card * ((k + 1) ^ d - (k - 1) ^ d) := by
      have hsum : (∑ m ∈ ΛM, (Finset.univ.filter fun g : Fin d → Fin M ↦ isBad m g).card) ≤
          ∑ _m ∈ ΛM, ((k + 1) ^ d - (k - 1) ^ d) :=
        Finset.sum_le_sum fun m _ ↦
          card_bad_blocks_le N (show 1 ≤ k by omega) m _ fun g hg ↦ (Finset.mem_filter.mp hg).2
      rw [Finset.sum_const, smul_eq_mul] at hsum; exact le_trans Finset.card_biUnion_le hsum
    have h2 : badUnion.card * B < M ^ d * B := by
      calc badUnion.card * B
          ≤ (ΛM.card * ((k + 1) ^ d - (k - 1) ^ d)) * B := Nat.mul_le_mul_right B h1
        _ = (ΛM.card * B) * ((k + 1) ^ d - (k - 1) ^ d) := by ring
        _ ≤ ((M + 2 * k) ^ d * C) * ((k + 1) ^ d - (k - 1) ^ d) := Nat.mul_le_mul_right _ hpack
        _ = (M + 2 * k) ^ d * (C * ((k + 1) ^ d - (k - 1) ^ d)) := by ring
        _ < M ^ d * B := hM_ineq
    have hlt := Nat.lt_of_mul_lt_mul_right h2
    rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hgood : ∃ g₀ : Fin d → Fin M, g₀ ∉ badUnion := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hbad_lt; exact lt_irrefl _ hbad_lt
  rcases hgood with ⟨g₀, hg₀_good⟩
  have hg₀_not_bad : ∀ m ∈ ΛM, ¬ isBad m g₀ := fun m hm hbad ↦
    hg₀_good (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hbad⟩⟩)
  have hblock_sub : block g₀ ⊆ boxM := fun x hx j ↦
    ⟨le_trans (Nat.cast_nonneg _) (hx j).1,
      lt_of_lt_of_le (hx j).2 (Nat.cast_le.mpr (Nat.mul_le_mul_right (N j) (g₀ j).2))⟩
  let ΛG : Set (ProdZMod N) :=
    {v | ∃ m ∈ Λ, projZMod N m = v ∧ ∃ x ∈ block g₀, x - m ∈ liftedSet N P_G k}
  apply hnot; rw [isTile_iff]
  refine ⟨ΛG, (isTileWith_iff_unique_translate P_G ΛG).mpr ⟨hP_ne, fun u ↦ ?_⟩⟩
  let base : Fin d → ℤ := fun j ↦ (((g₀ j : ℕ) * N j : ℕ) : ℤ)
  let x₀ : Fin d → ℤ := base + boxSection N u
  have hx₀_block : x₀ ∈ block g₀ := fun j ↦ by
    have hb := boxSection_mem_box N u j; dsimp [x₀, base]; exact ⟨by linarith, by linarith⟩
  have hx₀_proj : projZMod N x₀ = u := by ext j; simp [x₀, base]
  rcases hΛ_tile x₀ with ⟨m₀, ⟨hm₀Λ, hx₀m₀⟩, hm₀_uniq⟩
  refine ⟨projZMod N m₀, ⟨⟨m₀, hm₀Λ, rfl, x₀, hx₀_block, hx₀m₀⟩, ?_⟩, ?_⟩
  · have := hx₀m₀.2; rwa [map_sub, hx₀_proj] at this
  · rintro v ⟨⟨m₁, hm₁Λ, rfl, x₁, hx₁_block, hx₁m₁⟩, huv⟩
    have hx₀_boxK : ∀ j, 0 ≤ x₀ j - m₁ j ∧ x₀ j - m₁ j < ((k * N j : ℕ) : ℤ) := by
      by_contra hnotK
      exact hg₀_not_bad m₁ (hmem_ΛM hm₁Λ (hblock_sub hx₁_block) hx₁m₁)
        ⟨⟨x₁, hx₁_block, hx₁m₁.1⟩, ⟨x₀, hx₀_block, hnotK⟩⟩
    rw [hm₀_uniq m₁ ⟨hm₁Λ, hx₀_boxK, by rwa [map_sub, hx₀_proj]⟩]

/-! #### 4b. Non-Spectrality Discrete Lift -/

/-- Canonical frequency vector in $\mathbb{R}^d$ associated to $\gamma \in \prod_j
\mathbb{Z}_{N_j}$. -/
noncomputable def freqOfZMod {d : ℕ} (N : Fin d → ℕ) (γ : ProdZMod N) : Fin d → ℝ :=
  fun j ↦ ((γ j).val : ℝ) / (N j : ℝ)
theorem freqOfZMod_def {d : ℕ} (N : Fin d → ℕ) :
    freqOfZMod N = fun γ j ↦ ((γ j).val : ℝ) / (N j : ℝ) := by rfl
@[simp] theorem freqOfZMod_apply {d : ℕ} (N : Fin d → ℕ) (γ : ProdZMod N) (j : Fin d) :
    freqOfZMod N γ j = ((γ j).val : ℝ) / (N j : ℝ) := by rfl

theorem expZ_freqOfZMod_boxSection {d : ℕ} (N : Fin d → ℕ) [∀ j, NeZero (N j)]
    (γ g : ProdZMod N) : expZ (freqOfZMod N γ) (boxSection N g) = charProdZMod N γ g := by
  rw [expZ_apply, charProdZMod_apply]
  have hsum :
      2 * Real.pi * Complex.I *
        ((∑ j : Fin d, ((boxSection N g j : ℝ) * freqOfZMod N γ j) : ℝ) : ℂ) =
      ∑ j : Fin d,
        2 * Real.pi * Complex.I * ((((γ j).val * (g j).val : ℕ) : ℤ) : ℂ) / (N j : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [boxSection_apply, freqOfZMod_apply, Int.cast_natCast, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_mul, Int.cast_mul]; ring
  rw [hsum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show γ j * g j = ((((γ j).val * (g j).val : ℕ) : ℤ) : ZMod (N j)) by simp,
    ZMod.stdAddChar_coe]

theorem fourierFinsetZ_boxLift_freqOfZMod {d : ℕ} (N : Fin d → ℕ) [∀ j, NeZero (N j)]
    (P_G : Set (ProdZMod N)) (γ : ProdZMod N) :
    fourierFinsetZ ((Set.toFinite P_G).toFinset.image (boxSection N)) (freqOfZMod N γ) =
      fourierTransform (setIndicator P_G) (charProdZMod N γ) := by
  classical
  rw [fourierFinsetZ_apply, Finset.sum_image (fun a _ b _ h ↦ boxSection_injective N h),
    fourierTransform_setIndicator_apply,
    show (Set.toFinite P_G).toFinset = Finset.univ.filter (· ∈ P_G) by ext g; simp]
  exact Finset.sum_congr rfl fun g _ ↦ expZ_freqOfZMod_boxSection N γ g

theorem fourierFinsetZ_liftedFinset {d : ℕ} (N : Fin d → ℕ) [∀ j, NeZero (N j)]
    (P_G : Set (ProdZMod N)) (k : ℕ) (ξ : Fin d → ℝ) :
    fourierFinsetZ (liftedFinset N P_G k) ξ =
      fourierFinsetZ ((Set.toFinite P_G).toFinset.image (boxSection N)) ξ *
        ∏ j : Fin d, ∑ r ∈ Finset.range k,
          Complex.exp (2 * Real.pi * Complex.I * (((N j : ℝ) * ξ j : ℝ) : ℂ)) ^ r := by
  classical
  rw [fourierFinsetZ_apply, sum_liftedFinset, fourierFinsetZ_apply,
    Finset.sum_image (fun a _ b _ h ↦ boxSection_injective N h)]
  simp_rw [expZ_add_right, ← Finset.mul_sum, ← Finset.sum_mul]; congr 1
  let f : Fin d → Fin k → ℂ := fun j r ↦
    Complex.exp (2 * Real.pi * Complex.I * (((N j : ℝ) * ξ j : ℝ) : ℂ)) ^ (r : ℕ)
  have hexp_grid (m : Fin d → Fin k) : expZ ξ (gridVec N m) = ∏ j : Fin d, f j (m j) := by
    rw [expZ_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [f]; rw [← Complex.exp_nat_mul]; congr 1; rw [gridVec_apply]; push_cast; ring
  simp_rw [hexp_grid]; rw [(Fintype.prod_sum f).symm]
  exact Finset.prod_congr rfl fun j _ ↦
    Fin.sum_univ_eq_sum_range
      (fun r ↦ Complex.exp (2 * Real.pi * Complex.I * (((N j : ℝ) * ξ j : ℝ) : ℂ)) ^ r) k

private theorem geom_sum_exp_ne_zero {k : ℕ} (hk : 0 < k) {θ : ℝ}
    (hθ : (∃ m : ℤ, θ = (m : ℝ)) ∨ (∀ m : ℤ, (k : ℝ) * θ ≠ (m : ℝ))) :
    ∑ r ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ^ r ≠ 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  rcases hθ with ⟨m, rfl⟩ | hnot
  · have hz : z = 1 := by
      dsimp [z]
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hz, hk.ne']
  · have hzk : z ^ k ≠ 1 := fun h1 ↦ by
      dsimp [z] at h1; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hC : (k : ℂ) * (θ : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi (by
        calc ((k : ℂ) * (θ : ℂ)) * (2 * Real.pi * Complex.I)
            = (k : ℂ) * (2 * Real.pi * Complex.I * (θ : ℂ)) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm)
      exact hnot m (by exact_mod_cast hC)
    intro hsum; have hmul := geom_sum_mul z k; rw [hsum, zero_mul] at hmul
    exact hzk (sub_eq_zero.mp hmul.symm)

/-- **Non-spectrality discrete lift**: if $P_G$ is nonempty and not spectral in `ProdZMod N`,
then `liftedSet N P_G k` is not spectral in $\mathbb{Z}^d$ for all sufficiently large $k$. -/
theorem not_isSpectralZ_liftedSet_of_not_isSpectral {d : ℕ} {N : Fin d → ℕ} [∀ j, NeZero (N j)]
    {P_G : Set (ProdZMod N)} (hP_ne : P_G.Nonempty) (hnot : ¬ IsSpectral P_G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → ¬ IsSpectralZ (liftedSet N P_G k) := by
  classical
  let P₀ : Finset (Fin d → ℤ) := (Set.toFinite P_G).toFinset.image (boxSection N)
  let S₀ : Finset (ProdZMod N) :=
    Finset.univ.filter fun γ ↦ fourierTransform (setIndicator P_G) (charProdZMod N γ) ≠ 0
  have h0_mem : (0 : ProdZMod N) ∈ S₀ := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ 0, ?_⟩
    rw [charProdZMod_zero, fourierTransform_setIndicator_zero]
    exact_mod_cast ((Set.ncard_pos (Set.toFinite P_G)).mpr hP_ne).ne'
  have hrad (γ : ProdZMod N) :
      ∃ δ : ℝ, 0 < δ ∧
        (γ ∈ S₀ → ∀ η : Fin d → ℝ, (∀ j, |η j| < δ) →
          fourierFinsetZ P₀ (freqOfZMod N γ + η) ≠ 0) := by
    by_cases hγ : γ ∈ S₀
    · have hne : fourierFinsetZ P₀ (freqOfZMod N γ) ≠ 0 := by
        rw [fourierFinsetZ_boxLift_freqOfZMod]; exact (Finset.mem_filter.mp hγ).2
      have hopen : IsOpen {ξ : Fin d → ℝ | fourierFinsetZ P₀ ξ ≠ 0} :=
        isOpen_ne_fun (continuous_fourierFinsetZ P₀) continuous_const
      rcases Metric.isOpen_iff.mp hopen (freqOfZMod N γ) hne with ⟨δ, hδ_pos, hball⟩
      refine ⟨δ, hδ_pos, fun _ η hη ↦ hball ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      exact fun j ↦ by simpa [Real.dist_eq] using hη j
    · exact ⟨1, one_pos, fun h ↦ (hγ h).elim⟩
  choose δf hδf_pos hδf_ne using hrad
  let δ : ℝ := S₀.inf' ⟨0, h0_mem⟩ δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ⟨0, h0_mem⟩).mpr fun γ _ ↦ hδf_pos γ
  have hδ_ne : ∀ γ ∈ S₀, ∀ η : Fin d → ℝ, (∀ j, |η j| < δ) →
      fourierFinsetZ P₀ (freqOfZMod N γ + η) ≠ 0 := fun γ hγ η hη ↦
    hδf_ne γ hγ η fun j ↦ lt_of_lt_of_le (hη j) (Finset.inf'_le δf hγ)
  let K : ℕ := Nat.floor (1 / δ) + 1
  refine ⟨K, Nat.succ_le_succ (Nat.zero_le _), fun k hk hspec ↦ ?_⟩
  rcases hspec with ⟨S, Qf, hQf_coe, _, hS_fin, hS_card, hS_pair⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk
  have hK_gt : 1 / δ < (K : ℝ) := by
    simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / δ)
  have hk_inv_lt : ∀ j : Fin d, (1 : ℝ) / ((k * N j : ℕ) : ℝ) < δ := fun j ↦ by
    have hNj : 1 ≤ N j := Nat.pos_of_ne_zero (NeZero.ne (N j))
    have hK_le : (K : ℝ) ≤ ((k * N j : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_trans hk (Nat.le_mul_of_pos_right k hNj))
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hk_pos hNj))]
    have h1 : 1 < δ * (K : ℝ) := (div_lt_iff₀' hδ_pos).mp hK_gt; nlinarith
  have hQf_eq : Qf = liftedFinset N P_G k :=
    Finset.coe_injective (hQf_coe.trans (coe_liftedFinset ..).symm)
  subst hQf_eq
  let aOf (ξ : Fin d → ℝ) (j : Fin d) : ℕ := Int.toNat ⌊(N j : ℝ) * Int.fract (ξ j)⌋
  let uOf (ξ : Fin d → ℝ) (j : Fin d) : ℝ := (N j : ℝ) * Int.fract (ξ j) - (aOf ξ j : ℝ)
  let rNat (ξ : Fin d → ℝ) (j : Fin d) : ℕ := Int.toNat ⌊(k : ℝ) * uOf ξ j⌋
  let vOf (ξ : Fin d → ℝ) (j : Fin d) : ℝ := (k : ℝ) * uOf ξ j - (rNat ξ j : ℝ)
  have hfl_bounds (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ t - ((Int.toNat ⌊t⌋ : ℕ) : ℝ) ∧ t - ((Int.toNat ⌊t⌋ : ℕ) : ℝ) < 1 := by
    have heq : ((Int.toNat ⌊t⌋ : ℕ) : ℝ) = (⌊t⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht)
    rw [heq]
    exact ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  have hu_bounds (ξ : Fin d → ℝ) (j : Fin d) : 0 ≤ uOf ξ j ∧ uOf ξ j < 1 :=
    hfl_bounds _ (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  have hr_lt (ξ : Fin d → ℝ) (j : Fin d) : rNat ξ j < k := by
    have hlt : (⌊(k : ℝ) * uOf ξ j⌋ : ℝ) < (k : ℝ) :=
      lt_of_le_of_lt (Int.floor_le _)
        (by simpa using mul_lt_mul_of_pos_left (hu_bounds ξ j).2 (Nat.cast_pos.mpr hk_pos))
    have hltZ : ⌊(k : ℝ) * uOf ξ j⌋ < (k : ℤ) := by exact_mod_cast hlt
    dsimp [rNat]; omega
  have hv_bounds (ξ : Fin d → ℝ) (j : Fin d) : 0 ≤ vOf ξ j ∧ vOf ξ j < 1 :=
    hfl_bounds _ (mul_nonneg (Nat.cast_nonneg k) (hu_bounds ξ j).1)
  have hξ_decomp (ξ : Fin d → ℝ) (j : Fin d) :
      ξ j = (⌊ξ j⌋ : ℝ) + (aOf ξ j : ℝ) / (N j : ℝ) +
        (rNat ξ j : ℝ) / ((k * N j : ℕ) : ℝ) + vOf ξ j / ((k * N j : ℕ) : ℝ) := by
    have hNj : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N j))
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    dsimp [vOf, uOf]; rw [Int.fract]; push_cast; field_simp [hNj, hkR]; ring
  let rOf (ξ : Fin d → ℝ) : Fin d → Fin k := fun j ↦ ⟨rNat ξ j, hr_lt ξ j⟩
  let γOf (ξ : Fin d → ℝ) : ProdZMod N := fun j ↦ (aOf ξ j : ZMod (N j))
  have hfiber_orth {ξ₁ ξ₂ : Fin d → ℝ} (h₁ : ξ₁ ∈ S) (h₂ : ξ₂ ∈ S) (hne : ξ₁ ≠ ξ₂)
      (hr : rOf ξ₁ = rOf ξ₂) :
      fourierTransform (setIndicator P_G) (charProdZMod N (γOf ξ₁ - γOf ξ₂)) = 0 := by
    have hzero := hS_pair h₁ h₂ hne; dsimp only at hzero
    rw [fourierFinsetZ_liftedFinset] at hzero
    let η : Fin d → ℝ := fun j ↦ (vOf ξ₁ j - vOf ξ₂ j) / ((k * N j : ℕ) : ℝ)
    have hdiff (j : Fin d) :
        (ξ₁ - ξ₂) j = (⌊ξ₁ j⌋ - ⌊ξ₂ j⌋ : ℤ) +
          (((aOf ξ₁ j : ℤ) - (aOf ξ₂ j : ℤ) : ℤ) : ℝ) / (N j : ℝ) + η j := by
      have hrj : rNat ξ₁ j = rNat ξ₂ j := congr_arg Fin.val (congr_fun hr j)
      have hNj : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N j))
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      simp only [Pi.sub_apply, η]; conv_lhs => rw [hξ_decomp ξ₁ j, hξ_decomp ξ₂ j, hrj]
      push_cast; field_simp [hNj, hkR]; ring
    have hprod_ne :
        (∏ j : Fin d, ∑ r ∈ Finset.range k,
          Complex.exp (2 * Real.pi * Complex.I * (((N j : ℝ) * (ξ₁ - ξ₂) j : ℝ) : ℂ)) ^ r) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ geom_sum_exp_ne_zero hk_pos ?_
      have hNj : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N j))
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      set Mj : ℤ := (N j : ℤ) * (⌊ξ₁ j⌋ - ⌊ξ₂ j⌋) + ((aOf ξ₁ j : ℤ) - (aOf ξ₂ j : ℤ))
      have hNξ : (N j : ℝ) * (ξ₁ - ξ₂) j = (Mj : ℝ) + (vOf ξ₁ j - vOf ξ₂ j) / (k : ℝ) := by
        rw [hdiff j]; dsimp [Mj, η]; push_cast; field_simp [hNj, hkR]
      by_cases hv : vOf ξ₁ j = vOf ξ₂ j
      · exact Or.inl ⟨Mj, by rw [hNξ, hv, sub_self, zero_div, add_zero]⟩
      · refine Or.inr fun m hm ↦ ?_
        have hv1 := hv_bounds ξ₁ j; have hv2 := hv_bounds ξ₂ j
        have hkn : (k : ℝ) * ((N j : ℝ) * (ξ₁ - ξ₂) j) =
            ((k : ℤ) * Mj : ℤ) + (vOf ξ₁ j - vOf ξ₂ j) := by
          rw [hNξ, mul_add, mul_div_cancel₀ _ hkR]; push_cast; ring
        have hdv : vOf ξ₁ j - vOf ξ₂ j = ((m - (k : ℤ) * Mj : ℤ) : ℝ) := by
          push_cast at hkn ⊢; linarith
        have h1Z : (-1 : ℤ) < m - (k : ℤ) * Mj := by
          exact_mod_cast (show (-1 : ℝ) < ((m - (k : ℤ) * Mj : ℤ) : ℝ) by linarith)
        have h2Z : m - (k : ℤ) * Mj < 1 := by
          exact_mod_cast (show ((m - (k : ℤ) * Mj : ℤ) : ℝ) < 1 by linarith)
        rw [show m - (k : ℤ) * Mj = 0 by omega, Int.cast_zero] at hdv; exact hv (sub_eq_zero.mp hdv)
    have hP0_zero : fourierFinsetZ P₀ (ξ₁ - ξ₂) = 0 :=
      (mul_eq_zero.mp hzero).resolve_right hprod_ne
    have hη_small : ∀ j, |η j| < δ := fun j ↦ by
      have hv1 := hv_bounds ξ₁ j; have hv2 := hv_bounds ξ₂ j
      have hkN_pos : (0 : ℝ) < ((k * N j : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hk_pos (Nat.pos_of_ne_zero (NeZero.ne (N j))))
      dsimp [η]; rw [abs_div, abs_of_pos hkN_pos]
      exact lt_trans (div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hkN_pos)
        (hk_inv_lt j)
    have hex (j : Fin d) :
        ∃ q : ℤ, (aOf ξ₁ j : ℤ) - (aOf ξ₂ j : ℤ) =
          (((γOf ξ₁ - γOf ξ₂) j).val : ℤ) + q * (N j : ℤ) := by
      set diffZ : ℤ := (aOf ξ₁ j : ℤ) - (aOf ξ₂ j : ℤ) - (((γOf ξ₁ - γOf ξ₂) j).val : ℤ)
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ (N j)).mp
        (by dsimp [diffZ, γOf]; push_cast; simp) with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
    choose q hq using hex
    have hm : ξ₁ - ξ₂ = (freqOfZMod N (γOf ξ₁ - γOf ξ₂) + η) +
        fun j ↦ ((⌊ξ₁ j⌋ - ⌊ξ₂ j⌋ + q j : ℤ) : ℝ) := funext fun j ↦ by
      have hNj : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N j))
      have hqR : (((aOf ξ₁ j : ℤ) - (aOf ξ₂ j : ℤ) : ℤ) : ℝ) =
          (((γOf ξ₁ - γOf ξ₂) j).val : ℝ) + (q j : ℝ) * (N j : ℝ) := by exact_mod_cast hq j
      rw [hdiff j, hqR, add_div, mul_div_cancel_right₀ _ hNj]
      simp only [Pi.add_apply, freqOfZMod_apply]; push_cast; ring
    rw [hm, fourierFinsetZ_add_int] at hP0_zero
    by_contra hne0
    exact hδ_ne (γOf ξ₁ - γOf ξ₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
      η hη_small hP0_zero
  let Sfin := hS_fin.toFinset
  have hSfin_card : Sfin.card = k ^ d * P_G.ncard := by
    rw [← Set.ncard_eq_toFinset_card S hS_fin, hS_card, card_liftedFinset]
  have hfiber_le (r₀ : Fin d → Fin k) : (Sfin.filter fun ξ ↦ rOf ξ = r₀).card ≤ P_G.ncard - 1 := by
    let F := Sfin.filter fun ξ ↦ rOf ξ = r₀
    let Tfin : Finset (AddChar (ProdZMod N) ℂ) := F.image fun ξ ↦ charProdZMod N (γOf ξ)
    have hinj : Set.InjOn (fun ξ ↦ charProdZMod N (γOf ξ)) (F : Set (Fin d → ℝ)) := by
      intro ξ₁ h₁ ξ₂ h₂ heq; by_contra hne
      have h₁' := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      have h₂' := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      have h0 := hfiber_orth (hS_fin.mem_toFinset.mp h₁'.1) (hS_fin.mem_toFinset.mp h₂'.1)
        hne (h₁'.2.trans h₂'.2.symm)
      rw [charProdZMod_injective N heq, sub_self, charProdZMod_zero,
        fourierTransform_setIndicator_zero] at h0
      exact (Nat.cast_ne_zero.mpr ((Set.ncard_pos (Set.toFinite P_G)).mpr hP_ne).ne') h0
    have horth : IsPairwiseOrthogonalOn P_G (Tfin : Set (AddChar (ProdZMod N) ℂ)) := by
      rw [isPairwiseOrthogonalOn_iff]; intro χ₁ hχ₁ χ₂ hχ₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hχ₁) with ⟨ξ₁, h₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hχ₂) with ⟨ξ₂, h₂, rfl⟩
      have h₁' := Finset.mem_filter.mp h₁; have h₂' := Finset.mem_filter.mp h₂
      rw [← charProdZMod_sub]
      exact hfiber_orth (hS_fin.mem_toFinset.mp h₁'.1) (hS_fin.mem_toFinset.mp h₂'.1)
        (fun h ↦ hne (congr_arg (fun ξ ↦ charProdZMod N (γOf ξ)) h)) (h₁'.2.trans h₂'.2.symm)
    have hcard_eq : (Tfin : Set (AddChar (ProdZMod N) ℂ)).ncard = F.card := by
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
    have hle := horth.ncard_le hP_ne
    have hne_card : (Tfin : Set (AddChar (ProdZMod N) ℂ)).ncard ≠ P_G.ncard := fun heq ↦
      hnot ((isSpectral_iff P_G).mpr ⟨(Tfin : Set _), (isSpectrum_iff ..).mpr ⟨hP_ne, heq, horth⟩⟩)
    change F.card ≤ P_G.ncard - 1; omega
  have hsum_le : Sfin.card ≤ k ^ d * (P_G.ncard - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rOf) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    calc _ ≤ ∑ _r₀ : Fin d → Fin k, (P_G.ncard - 1) := Finset.sum_le_sum fun r₀ _ ↦ hfiber_le r₀
      _ = k ^ d * (P_G.ncard - 1) := by simp [Fintype.card_fin]
  have hlt : k ^ d * (P_G.ncard - 1) < k ^ d * P_G.ncard :=
    Nat.mul_lt_mul_of_pos_left
      (Nat.sub_lt ((Set.ncard_pos (Set.toFinite P_G)).mpr hP_ne) Nat.one_pos) (Nat.pow_pos hk_pos)
  omega

/-! ### 5. Concrete Isomorphism $G \times H \cong \mathbb{Z}_{6p}^4 \times \mathbb{Z}_{6q}$ -/

/-- The five cyclic dimensions $(6p, 6p, 6p, 6p, 6q)$ of $\mathbb{Z}_{6p}^4 \times
\mathbb{Z}_{6q}$. -/
abbrev boxDims (p q : ℕ) : Fin 5 → ℕ := ![6 * p, 6 * p, 6 * p, 6 * p, 6 * q]
theorem boxDims_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (j : Fin 5) : 0 < boxDims p q j := by
  fin_cases j <;> simp [hp, hq]
/-- Each coordinate of `boxDims p q` is nonzero when `p` and `q` are nonzero. -/
scoped instance instNeZeroBoxDims {p q : ℕ} [NeZero p] [NeZero q] (j : Fin 5) :
    NeZero (boxDims p q j) :=
  ⟨(boxDims_pos (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.pos_of_ne_zero (NeZero.ne q)) j).ne'⟩
theorem coprime_six_of_prime_gt_three {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) : Nat.Coprime 6 r := by
  rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]; intro hdvd
  rcases hr.dvd_mul.mp (show r ∣ 2 * 3 from hdvd) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h3; omega
theorem coprime_six_q_of_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_gt : 6 * p ^ 4 < q) :
    Nat.Coprime 6 q := by
  have : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp.one_le
  exact coprime_six_of_prime_gt_three hq (by omega)
/-- Explicit additive group isomorphism $G \times H \simeq_+ \mathbb{Z}_{6p}^4 \times
\mathbb{Z}_{6q}$ via `ZMod.chineseRemainder`. -/
noncomputable def groupEAddEquiv {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) :
    (GroupG q × GroupH p) ≃+ ProdZMod (boxDims p q) :=
  let e6p : ZMod 6 × ZMod p ≃+ ZMod (6 * p) :=
    (ZMod.chineseRemainder (coprime_six_of_prime_gt_three Fact.out hp3)).toAddEquiv.symm
  let e6q : ZMod 6 × ZMod q ≃+ ZMod (6 * q) :=
    (ZMod.chineseRemainder (coprime_six_q_of_gt Fact.out Fact.out hq)).toAddEquiv.symm
  { toFun := fun gh j ↦ match j with
      | ⟨0, _⟩ => e6p (gh.1.1 0, gh.2 0) | ⟨1, _⟩ => e6p (gh.1.1 1, gh.2 1)
      | ⟨2, _⟩ => e6p (gh.1.1 2, gh.2 2) | ⟨3, _⟩ => e6p (gh.1.1 3, gh.2 3)
      | ⟨4, _⟩ => e6q (gh.1.1 4, gh.1.2)
    invFun := fun y ↦
      ((fun j ↦ match j with
        | ⟨0, _⟩ => (e6p.symm (y 0)).1 | ⟨1, _⟩ => (e6p.symm (y 1)).1
        | ⟨2, _⟩ => (e6p.symm (y 2)).1 | ⟨3, _⟩ => (e6p.symm (y 3)).1
        | ⟨4, _⟩ => (e6q.symm (y 4)).1,
        (e6q.symm (y 4)).2),
       fun j ↦ match j with
        | ⟨0, _⟩ => (e6p.symm (y 0)).2 | ⟨1, _⟩ => (e6p.symm (y 1)).2
        | ⟨2, _⟩ => (e6p.symm (y 2)).2 | ⟨3, _⟩ => (e6p.symm (y 3)).2)
    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
      refine Prod.ext (Prod.ext ?_ (by simp [e6q])) ?_ <;>
        (ext j; fin_cases j <;> simp [e6p, e6q])
    right_inv := fun y ↦ funext fun j ↦ match j with
      | ⟨0, _⟩ => e6p.apply_symm_apply (y 0) | ⟨1, _⟩ => e6p.apply_symm_apply (y 1)
      | ⟨2, _⟩ => e6p.apply_symm_apply (y 2) | ⟨3, _⟩ => e6p.apply_symm_apply (y 3)
      | ⟨4, _⟩ => e6q.apply_symm_apply (y 4)
    map_add' := fun x y ↦ funext fun j ↦ match j with
      | ⟨0, _⟩ => e6p.map_add (x.1.1 0, x.2 0) (y.1.1 0, y.2 0)
      | ⟨1, _⟩ => e6p.map_add (x.1.1 1, x.2 1) (y.1.1 1, y.2 1)
      | ⟨2, _⟩ => e6p.map_add (x.1.1 2, x.2 2) (y.1.1 2, y.2 2)
      | ⟨3, _⟩ => e6p.map_add (x.1.1 3, x.2 3) (y.1.1 3, y.2 3)
      | ⟨4, _⟩ => e6q.map_add (x.1.1 4, x.1.2) (y.1.1 4, y.1.2) }
theorem groupEAddEquiv_apply_four {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (gh : GroupG q × GroupH p) :
    groupEAddEquiv hp3 hq gh 4 =
      (ZMod.chineseRemainder (coprime_six_q_of_gt Fact.out Fact.out hq)).symm
        (gh.1.1 4, gh.1.2) := by rfl

end Papers.arxiv_2410_04948
