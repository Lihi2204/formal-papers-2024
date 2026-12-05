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

public import Papers.arxiv_2410_04948.Defs

/-!
# Section 3 Product-Group Tensor Functions, Shifted Product Sets $P_t$, and Lemmas 3.2–3.3

This module formalizes the product-group operations, the shifted product set $P_t$ (Equation (1)),
Lemma 3.2, Lemma 3.3, and the Fourier transform factorization (Equation (4)) from Section 3 of
Kiss, Londner, Matolcsi, and Somlai, *A lonely weak tile* (`arXiv:2410.04948`):

1. **Product Group Tensor Functions** (`main.tex:222–223`):
   - `tensorFun` ($u \otimes v$), its convolution factorization
     $u \otimes v = (u \otimes \delta_{0_H}) * (\delta_{0_G} \otimes v)$
     (`tensorFun_eq_discreteConv`), componentwise convolution (`discreteConv_tensorFun`), and
     Fourier transform factorization $\widehat{u \otimes v} = \hat{u} \otimes \hat{v}$
     (`fourierTransform_tensorFun`).
2. **Shifted Product Set $P_t$** (Equation (1), `\label{pt}`, `main.tex:228–232`):
   - `shiftedProduct` $P_t = \bigcup_{a \in A} \{a\} \times (t(a) + B)$, equivalence with the
     bindexed union (`shiftedProduct_eq_biUnion`), $P_0 = A \times B$ (`shiftedProduct_zero`),
     and $|P_t| = |A| \cdot |B|$ (`ncard_shiftedProduct`).
3. **Lemma 3.2** (`main.tex:234–240`):
   - `not_isTile_shiftedProduct`: for every map $t : G \to H$, if $B$ is nonempty and not a tile
     in $H$, then $P_t$ is not a tile in $G \times H$.
4. **Lemma 3.3** (`main.tex:245–254`):
   - `pdTilesWeakly_shiftedProduct` and `pdTilesWeakly_shiftedProduct_of_isTile_of_isSpectral`:
     for every map $t : G \to H$, if $A$ pd-tiles $G$ (e.g. $A$ is a tile) and $B$ pd-tiles $H$
     (e.g. $B$ is spectral), then $P_t$ pd-tiles $G \times H$.
5. **Equation (4)** (`\label{ft}`, `main.tex:267–270`):
   - `fourierTransform_shiftedProduct`:
     $\hat{1}_{P_t}(\gamma, \rho) = \hat{1}_B(\rho) \sum_{a \in A} \gamma(a)\rho(t(a))$.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2410_04948

/-- Tensor product $(u \otimes v)(g, h) = u(g) v(h)$ of functions on $G$ and $H$
(`main.tex:222–223`). -/
def tensorFun {G H : Type*} (u : G → ℂ) (v : H → ℂ) (p : G × H) : ℂ :=
  u p.1 * v p.2

theorem tensorFun_def {G H : Type*} (u : G → ℂ) (v : H → ℂ) :
    tensorFun u v = fun p : G × H ↦ u p.1 * v p.2 := by rfl

@[simp]
theorem tensorFun_apply {G H : Type*} (u : G → ℂ) (v : H → ℂ) (p : G × H) :
    tensorFun u v p = u p.1 * v p.2 := by rfl

/-- Tensor product of additive characters $(\gamma \otimes \rho)(g, h) = \gamma(g)\rho(h)$ on
$G \times H$. -/
def prodAddChar {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (γ : AddChar G ℂ) (ρ : AddChar H ℂ) : AddChar (G × H) ℂ where
  toFun p := γ p.1 * ρ p.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

theorem prodAddChar_def {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (γ : AddChar G ℂ) (ρ : AddChar H ℂ) :
    (prodAddChar γ ρ : G × H → ℂ) = fun p ↦ γ p.1 * ρ p.2 := by rfl

@[simp]
theorem prodAddChar_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (γ : AddChar G ℂ) (ρ : AddChar H ℂ) (p : G × H) :
    prodAddChar γ ρ p = γ p.1 * ρ p.2 := by rfl

/-- Restriction of a product character $\psi \in \widehat{G \times H}$ to the first factor $G$. -/
def fstAddChar {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ψ : AddChar (G × H) ℂ) : AddChar G ℂ where
  toFun g := ψ (g, 0)
  map_zero_eq_one' := by
    change ψ (0 : G × H) = 1
    exact ψ.map_zero_eq_one
  map_add_eq_mul' g₁ g₂ := by
    have : (g₁ + g₂, (0 : H)) = (g₁, 0) + (g₂, 0) := by ext <;> simp
    rw [this, AddChar.map_add_eq_mul]

@[simp]
theorem fstAddChar_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ψ : AddChar (G × H) ℂ) (g : G) :
    fstAddChar ψ g = ψ (g, 0) := by rfl

/-- Restriction of a product character $\psi \in \widehat{G \times H}$ to the second factor $H$. -/
def sndAddChar {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ψ : AddChar (G × H) ℂ) : AddChar H ℂ where
  toFun h := ψ (0, h)
  map_zero_eq_one' := by
    change ψ (0 : G × H) = 1
    exact ψ.map_zero_eq_one
  map_add_eq_mul' h₁ h₂ := by
    have : ((0 : G), h₁ + h₂) = (0, h₁) + (0, h₂) := by ext <;> simp
    rw [this, AddChar.map_add_eq_mul]

@[simp]
theorem sndAddChar_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (ψ : AddChar (G × H) ℂ) (h : H) :
    sndAddChar ψ h = ψ (0, h) := by rfl

/-- **Equation (1)** (`\label{pt}`, `main.tex:228–230`): The shifted product set
$P_t = \bigcup_{a \in A} \{a\} \times (t(a) + B) \subseteq G \times H$. -/
def shiftedProduct {G H : Type*} [Sub H] (A : Set G) (B : Set H) (t : G → H) : Set (G × H) :=
  {p : G × H | p.1 ∈ A ∧ p.2 - t p.1 ∈ B}

theorem shiftedProduct_def {G H : Type*} [Sub H] (A : Set G) (B : Set H) (t : G → H) :
    shiftedProduct A B t = {p : G × H | p.1 ∈ A ∧ p.2 - t p.1 ∈ B} := by rfl

@[simp]
theorem mem_shiftedProduct_iff {G H : Type*} [Sub H]
    {A : Set G} {B : Set H} {t : G → H} {p : G × H} :
    p ∈ shiftedProduct A B t ↔ p.1 ∈ A ∧ p.2 - t p.1 ∈ B := by rfl

/-- Equivalence of `shiftedProduct` with the union-of-shifted-fibers formula
$\bigcup_{a \in A} \{a\} \times (t(a) + B)$ from Equation (1) (`main.tex:229`). -/
theorem shiftedProduct_eq_biUnion {G H : Type*} [AddCommGroup H]
    (A : Set G) (B : Set H) (t : G → H) :
    shiftedProduct A B t = ⋃ a ∈ A, ({a} : Set G) ×ˢ ((t a + ·) '' B) := by
  ext ⟨g, h⟩
  simp only [mem_shiftedProduct_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_image]
  constructor
  · rintro ⟨hg, hh⟩
    exact ⟨g, hg, rfl, h - t g, hh, by abel⟩
  · rintro ⟨a, ha, rfl, b, hb, rfl⟩
    exact ⟨ha, by simpa using hb⟩

/-- When $t = 0$, $P_0 = A \times B$ (`main.tex:232`). -/
@[simp]
theorem shiftedProduct_zero {G H : Type*} [AddCommGroup H] (A : Set G) (B : Set H) :
    shiftedProduct A B 0 = A ×ˢ B := by
  ext ⟨g, h⟩
  simp [shiftedProduct]

theorem ncard_shiftedProduct {G H : Type*} [AddCommGroup H]
    (A : Set G) (B : Set H) (t : G → H) :
    (shiftedProduct A B t).ncard = A.ncard * B.ncard := by
  let e : G × H ≃ G × H :=
    { toFun := fun p ↦ (p.1, p.2 - t p.1)
      invFun := fun p ↦ (p.1, p.2 + t p.1)
      left_inv := fun ⟨g, h⟩ ↦ by simp
      right_inv := fun ⟨g, h⟩ ↦ by simp }
  have himg : e '' shiftedProduct A B t = A ×ˢ B := by
    ext ⟨g, h⟩
    simp only [Set.mem_image, mem_shiftedProduct_iff, Set.mem_prod, Prod.exists, e,
      Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨g', h', ⟨hg', hh'⟩, rfl, rfl⟩
      exact ⟨hg', hh'⟩
    · rintro ⟨hg, hh⟩
      exact ⟨g, h + t g, ⟨hg, by simpa using hh⟩, rfl, by abel⟩
  rw [← Set.ncard_image_of_injective (shiftedProduct A B t) e.injective, himg, Set.ncard_prod]

theorem Nonempty.shiftedProduct {G H : Type*} [AddCommGroup H]
    {A : Set G} {B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) (t : G → H) :
    (shiftedProduct A B t).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  exact ⟨(a, t a + b), ha, by simpa using hb⟩

section ProductGroupFinite

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Convolution factorization of `tensorFun` (`main.tex:223`):
$u \otimes v = (u \otimes \delta_{0_H}) * (\delta_{0_G} \otimes v)$. -/
theorem tensorFun_eq_discreteConv [DecidableEq G] [DecidableEq H]
    (u : G → ℂ) (v : H → ℂ) :
    tensorFun u v =
      AddChar.discreteConv (tensorFun u (diracDelta (0 : H)))
        (tensorFun (diracDelta (0 : G)) v) := by
  ext ⟨g, h⟩
  rw [tensorFun_apply, AddChar.discreteConv_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single (0 : H)]
    · simp
    · intro y _ hy0; simp [hy0]
    · intro habs; exact (habs (Finset.mem_univ 0)).elim
  · intro x _ hxg
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have : g - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxg)
    simp [this]
  · intro habs; exact (habs (Finset.mem_univ g)).elim

/-- Discrete convolution of tensor products factors componentwise:
$(u_1 \otimes v_1) * (u_2 \otimes v_2) = (u_1 * u_2) \otimes (v_1 * v_2)$. -/
theorem discreteConv_tensorFun (u₁ u₂ : G → ℂ) (v₁ v₂ : H → ℂ) :
    AddChar.discreteConv (tensorFun u₁ v₁) (tensorFun u₂ v₂) =
      tensorFun (AddChar.discreteConv u₁ u₂) (AddChar.discreteConv v₁ v₂) := by
  ext ⟨g, h⟩
  rw [AddChar.discreteConv_apply, Fintype.sum_prod_type, tensorFun_apply,
    AddChar.discreteConv_apply, AddChar.discreteConv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [tensorFun_apply, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The Fourier transform of a tensor product factors (`main.tex:223`):
$\widehat{u \otimes v}(\gamma, \rho) = \hat{u}(\gamma)\hat{v}(\rho)$. -/
theorem fourierTransform_tensorFun (u : G → ℂ) (v : H → ℂ) (ψ : AddChar (G × H) ℂ) :
    fourierTransform (tensorFun u v) ψ =
      fourierTransform u (fstAddChar ψ) * fourierTransform v (sndAddChar ψ) := by
  rw [fourierTransform_apply, Fintype.sum_prod_type, fourierTransform_apply,
    fourierTransform_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hψ : ψ (g, h) = fstAddChar ψ g * sndAddChar ψ h := by
    have hsplit : (g, h) = (g, 0) + (0, h) := by ext <;> simp
    rw [hsplit, AddChar.map_add_eq_mul, fstAddChar_apply, sndAddChar_apply]
  rw [tensorFun_apply, hψ]
  ring

theorem fourierTransform_tensorFun_prodAddChar (u : G → ℂ) (v : H → ℂ)
    (γ : AddChar G ℂ) (ρ : AddChar H ℂ) :
    fourierTransform (tensorFun u v) (prodAddChar γ ρ) =
      fourierTransform u γ * fourierTransform v ρ := by
  rw [fourierTransform_tensorFun]
  congr 2 <;> ext x <;> simp

/-- **Lemma 3.2** (`main.tex:234–240`): For every map $t : G \to H$, if $B \subseteq H$ is
nonempty and is not a tile in $H$, then $P_t$ is not a tile in $G \times H$.

The proof follows `main.tex:237–240` directly: if $P_t$ tiles $G \times H$ with translation set
$M \subseteq G \times H$, restricting the tiling to $\{0_G\} \times H$ via those $m \in M$ with
$-m_1 \in A$ yields a translation set $\Lambda_H = \{m_2 + t(-m_1) \mid m \in M,\ -m_1 \in A\}$
that tiles $H$ by $B$, contradicting `¬ IsTile B`. -/
theorem not_isTile_shiftedProduct {A : Set G} {B : Set H}
    (hB_ne : B.Nonempty) (hB_not_tile : ¬ IsTile B) (t : G → H) :
    ¬ IsTile (shiftedProduct A B t) := by
  intro htile
  rw [isTile_iff] at htile
  rcases htile with ⟨M, hPtM⟩
  rw [isTileWith_iff_unique_translate] at hPtM
  rcases hPtM with ⟨_, huniq⟩
  let M₀ : Set (G × H) := {m ∈ M | -m.1 ∈ A}
  let φ : G × H → H := fun m ↦ m.2 + t (-m.1)
  apply hB_not_tile
  rw [isTile_iff]
  refine ⟨φ '' M₀, (isTileWith_iff_unique_translate B (φ '' M₀)).mpr ⟨hB_ne, fun h ↦ ?_⟩⟩
  rcases huniq (0, h) with ⟨m, ⟨hmM, hmPt⟩, hm_uniq⟩
  rw [mem_shiftedProduct_iff] at hmPt
  simp only [Prod.fst_sub, zero_sub, Prod.snd_sub] at hmPt
  have hm₀ : m ∈ M₀ := ⟨hmM, hmPt.1⟩
  have hmB' : h - φ m ∈ B := by
    have : h - φ m = h - m.2 - t (-m.1) := by dsimp [φ]; abel
    rw [this]; exact hmPt.2
  refine ⟨φ m, ⟨⟨m, hm₀, rfl⟩, hmB'⟩, ?_⟩
  rintro y ⟨⟨m', hm'₀, rfl⟩, hyB⟩
  have hm' : m' ∈ M ∧ (0, h) - m' ∈ shiftedProduct A B t := by
    refine ⟨hm'₀.1, ?_⟩
    rw [mem_shiftedProduct_iff]
    simp only [Prod.fst_sub, zero_sub, Prod.snd_sub]
    refine ⟨hm'₀.2, ?_⟩
    have : h - m'.2 - t (-m'.1) = h - φ m' := by dsimp [φ]; abel
    rw [this]; exact hyB
  rw [hm_uniq m' hm']

/-- Convolution of $1_{P_t}$ with $\delta_{0_G} \otimes w_B$ evaluates to $1_A \otimes 1_H$ when
$1_B * w_B = 1_H$ (`main.tex:249–250`). -/
theorem discreteConv_shiftedProduct_delta_tensor [DecidableEq G]
    (A : Set G) (B : Set H) (t : G → H) (wB : H → ℂ)
    (hwB : AddChar.discreteConv (setIndicator B) wB = setIndicator Set.univ) :
    AddChar.discreteConv (setIndicator (shiftedProduct A B t))
      (tensorFun (diracDelta (0 : G)) wB) =
      tensorFun (setIndicator A) (setIndicator Set.univ) := by
  ext ⟨g, h⟩
  rw [AddChar.discreteConv_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · have hsimp :
        (∑ y : H, setIndicator (shiftedProduct A B t) (g, y) *
          tensorFun (diracDelta (0 : G)) wB ((g, h) - (g, y))) =
          ∑ y : H, setIndicator (shiftedProduct A B t) (g, y) * wB (h - y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [tensorFun]
    rw [hsimp, tensorFun_apply, setIndicator_univ, mul_one]
    by_cases hg : g ∈ A
    · have hslice :
          (∑ y : H, setIndicator (shiftedProduct A B t) (g, y) * wB (h - y)) =
            AddChar.discreteConv (setIndicator B) wB (h - t g) := by
        rw [AddChar.discreteConv_apply]
        refine Fintype.sum_equiv (Equiv.subRight (t g)) _ _ fun y ↦ ?_
        rw [Equiv.subRight_apply]
        have hmem : (g, y) ∈ shiftedProduct A B t ↔ y - t g ∈ B := by
          simp [hg]
        have hsub : h - t g - (y - t g) = h - y := by abel
        rw [hsub]
        by_cases hy : y - t g ∈ B
        · have hy' : (g, y) ∈ shiftedProduct A B t := hmem.mpr hy
          rw [setIndicator_apply, Set.indicator_of_mem hy', setIndicator_apply,
            Set.indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
        · have hy' : (g, y) ∉ shiftedProduct A B t := fun h0 ↦ hy (hmem.mp h0)
          rw [setIndicator_apply, Set.indicator_of_notMem hy', setIndicator_apply,
            Set.indicator_of_notMem hy]
      rw [hslice, hwB]
      simp [hg]
    · have hzero :
          (∑ y : H, setIndicator (shiftedProduct A B t) (g, y) * wB (h - y)) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have : (g, y) ∉ shiftedProduct A B t := fun hmem ↦ hg hmem.1
        simp [this]
      rw [hzero]
      simp [hg]
  · intro x _ hxg
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have : g - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxg)
    simp [tensorFun, this]
  · intro habs; exact (habs (Finset.mem_univ g)).elim

/-- Equation (251) of `main.tex`: if $1_A * w_A = 1_G$ and $1_B * w_B = 1_H$, then
$1_{P_t} * (w_A \otimes w_B) = 1_{G \times H}$. -/
theorem discreteConv_shiftedProduct_tensorFun
    (A : Set G) (B : Set H) (t : G → H) (wA : G → ℂ) (wB : H → ℂ)
    (hwA : AddChar.discreteConv (setIndicator A) wA = setIndicator Set.univ)
    (hwB : AddChar.discreteConv (setIndicator B) wB = setIndicator Set.univ) :
    AddChar.discreteConv (setIndicator (shiftedProduct A B t)) (tensorFun wA wB) =
      setIndicator Set.univ := by
  classical
  have hcomm :
      tensorFun wA wB =
        AddChar.discreteConv (tensorFun (diracDelta (0 : G)) wB)
          (tensorFun wA (diracDelta (0 : H))) := by
    rw [AddChar.discreteConv_comm, ← tensorFun_eq_discreteConv]
  rw [hcomm, ← discreteConv_assoc, discreteConv_shiftedProduct_delta_tensor A B t wB hwB,
    discreteConv_tensorFun, hwA]
  ext ⟨g, h⟩
  rw [tensorFun_apply, discreteConv_diracDelta_right, setIndicator_univ, setIndicator_univ,
    setIndicator_univ, mul_one]

/-- **Lemma 3.3** (`main.tex:245–254`): If $A \subseteq G$ pd-tiles $G$ (e.g. $A$ is a tile) and
$B \subseteq H$ pd-tiles $H$ (e.g. $B$ is spectral), then for every map $t : G \to H$, the set
$P_t$ defined in Equation (1) pd-tiles $G \times H$. -/
theorem pdTilesWeakly_shiftedProduct {A : Set G} {B : Set H}
    (hA : PdTilesWeakly A) (hB : PdTilesWeakly B) (t : G → H) :
    PdTilesWeakly (shiftedProduct A B t) := by
  rw [pdTilesWeakly_iff] at hA hB ⊢
  rcases hA with ⟨wA, hwA⟩
  rcases hB with ⟨wB, hwB⟩
  rw [isPdTilingWeight_iff] at hwA hwB
  rcases hwA with ⟨hwA_nonneg, hwA0, hwA_conv, hwA_pd⟩
  rcases hwB with ⟨hwB_nonneg, hwB0, hwB_conv, hwB_pd⟩
  refine ⟨fun p ↦ wA p.1 * wB p.2, ?_⟩
  rw [isPdTilingWeight_iff]
  refine ⟨fun p ↦ mul_nonneg (hwA_nonneg p.1) (hwB_nonneg p.2), ?_, ?_, fun ψ ↦ ?_⟩
  · change wA 0 * wB 0 = 1
    rw [hwA0, hwB0, mul_one]
  · have hcast :
        (fun p : G × H ↦ ((wA p.1 * wB p.2 : ℝ) : ℂ)) =
          tensorFun (fun g ↦ (wA g : ℂ)) (fun h ↦ (wB h : ℂ)) := by
      ext ⟨g, h⟩; simp [tensorFun]
    rw [hcast]
    exact discreteConv_shiftedProduct_tensorFun A B t _ _ hwA_conv hwB_conv
  · have hcast :
        (fun p : G × H ↦ ((wA p.1 * wB p.2 : ℝ) : ℂ)) =
          tensorFun (fun g ↦ (wA g : ℂ)) (fun h ↦ (wB h : ℂ)) := by
      ext ⟨g, h⟩; simp [tensorFun]
    rw [hcast, fourierTransform_tensorFun]
    obtain ⟨hAre, hAim⟩ := hwA_pd (fstAddChar ψ)
    obtain ⟨hBre, hBim⟩ := hwB_pd (sndAddChar ψ)
    rw [Complex.mul_re, Complex.mul_im, hAim, hBim, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨mul_nonneg hAre hBre, mul_zero _⟩

/-- Specialization of **Lemma 3.3** (`main.tex:245–254`) to the paper's hypotheses that $A$ is a
tile in $G$ and $B$ is a spectral set in $H$. -/
theorem pdTilesWeakly_shiftedProduct_of_isTile_of_isSpectral {A : Set G} {B : Set H}
    (hA : IsTile A) (hB : IsSpectral B) (t : G → H) :
    PdTilesWeakly (shiftedProduct A B t) :=
  pdTilesWeakly_shiftedProduct hA.pdTilesWeakly hB.pdTilesWeakly t

/-- **Equation (4)** (`\label{ft}`, `main.tex:267–270`): For every map $t : G \to H$ and characters
$\gamma \in \hat{G}$, $\rho \in \hat{H}$,
$$\hat{1}_{P_t}(\gamma, \rho) = \hat{1}_B(\rho) \sum_{a \in A} \gamma(a)\rho(t(a)).$$ -/
theorem fourierTransform_shiftedProduct (A : Set G) [DecidablePred (· ∈ A)]
    (B : Set H) (t : G → H) (γ : AddChar G ℂ) (ρ : AddChar H ℂ) :
    fourierTransform (setIndicator (shiftedProduct A B t)) (prodAddChar γ ρ) =
      fourierTransform (setIndicator B) ρ *
        ∑ a ∈ Finset.univ.filter (· ∈ A), γ a * ρ (t a) := by
  classical
  rw [fourierTransform_apply, Fintype.sum_prod_type]
  have hrow (g : G) :
      (∑ h : H, setIndicator (shiftedProduct A B t) (g, h) * prodAddChar γ ρ (g, h)) =
        if g ∈ A then fourierTransform (setIndicator B) ρ * (γ g * ρ (t g)) else 0 := by
    by_cases hg : g ∈ A
    · simp only [hg, ↓reduceIte]
      rw [fourierTransform_apply, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.subRight (t g)) _ _ fun y ↦ ?_
      rw [Equiv.subRight_apply]
      have hmem : (g, y) ∈ shiftedProduct A B t ↔ y - t g ∈ B := by simp [hg]
      have hρ : ρ y = ρ (y - t g) * ρ (t g) := by
        rw [← AddChar.map_add_eq_mul, sub_add_cancel]
      rw [prodAddChar_apply, hρ]
      by_cases hy : y - t g ∈ B
      · have hy' : (g, y) ∈ shiftedProduct A B t := hmem.mpr hy
        rw [setIndicator_apply, Set.indicator_of_mem hy', setIndicator_apply,
          Set.indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
        ring
      · have hy' : (g, y) ∉ shiftedProduct A B t := fun h0 ↦ hy (hmem.mp h0)
        rw [setIndicator_apply, Set.indicator_of_notMem hy', setIndicator_apply,
          Set.indicator_of_notMem hy]
        ring
    · simp only [hg, ↓reduceIte]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      have : (g, h) ∉ shiftedProduct A B t := fun hmem ↦ hg hmem.1
      simp [this]
  simp_rw [hrow]
  rw [← Finset.sum_filter, ← Finset.mul_sum]

end ProductGroupFinite

end Papers.arxiv_2410_04948
