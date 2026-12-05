module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chiwere, Grady B. Wright,
   "Barycentric interpolation formulas for the sphere and the disk", arXiv:2410.05439,
   https://arxiv.org/abs/2410.05439, DOI: https://doi.org/10.1007/s10543-025-01055-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05439.Geometry

/-!
# Double Fourier Sphere (DFS) Symmetry, Parity Characterization, and Quotient Descent

This module formalizes the remaining core definitions and theorems of Section 2 of Michael
Chiwere and Grady B. Wright,
*Barycentric interpolation formulas for the sphere and the disk* (`arXiv:2410.05439`,
`paper.tex`, lines 403–560):

1. **BMC symmetry classes**:
   `IsBMC`, `IsBMCI`, `IsBMCII`, together with the pullback theorems `isBMCI_sphPullback` and
   `isBMCII_diskPullback`.
2. **Parity decomposition and Lemmas 1 & 2**:
   `dfsEvenPart`, `dfsOddPart`, additive reconstruction `dfsOddPart_add_dfsEvenPart`, general
   vector-space versions `isBMC_dfsSphereExtend_of_parity`, `isBMCI_dfsSphereExtend_of_parity`,
   `isBMC_dfsDiskExtend_of_parity`, `isBMCII_dfsDiskExtend_of_parity`, and complex-valued
   paper specializations `isBMC_dfsSphereExtend_complex`, `isBMCI_dfsSphereExtend_complex`,
   `isBMC_dfsDiskExtend_complex`, `isBMCII_dfsDiskExtend_complex`.
3. **Topological quotient descent to `C(Sphere2, E)` and `C(UnitDisk2, E)`**:
   `existsUnique_continuousMap_sphere2_of_isBMCI` and
   `existsUnique_continuousMap_unitDisk2_of_isBMCII`.
4. **Intended-domain non-vacuity and sharpness witnesses**:
   `sampleSphereFun_witness`, `sampleDiskFun_witness`, `exists_isBMC_not_isBMCI`, and
   `exists_isBMC_not_isBMCII`.

## Main declarations

* `Papers.arxiv_2410_05439.DoubleFourierSphere.IsBMC`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.IsBMCI`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.IsBMCII`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMCI_sphPullback`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMCII_diskPullback`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsEvenPart`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsOddPart`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.dfsOddPart_add_dfsEvenPart`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMC_dfsSphereExtend_of_parity`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMCI_dfsSphereExtend_of_parity`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMC_dfsSphereExtend_complex`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMCI_dfsSphereExtend_complex`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMC_dfsDiskExtend_of_parity`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMCII_dfsDiskExtend_of_parity`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMC_dfsDiskExtend_complex`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.isBMCII_dfsDiskExtend_complex`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.existsUnique_continuousMap_sphere2_of_isBMCI`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.existsUnique_continuousMap_unitDisk2_of_isBMCII`.
* `Papers.arxiv_2410_05439.DoubleFourierSphere.sampleSphereFun`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.sampleSphereFun_witness`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.sampleDiskFun`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.sampleDiskFun_witness`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.exists_isBMC_not_isBMCI`,
  `Papers.arxiv_2410_05439.DoubleFourierSphere.exists_isBMC_not_isBMCII`.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{sec:dfs}`, `\label{lemma:bmcII}`.

## Formalization Notes

See `Papers.arxiv_2410_05439.Geometry` for the documented typos in `\label{eq:ftilde_sph}`
and `\label{eq:ftilde_disk}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_05439.DoubleFourierSphere

open scoped Topology

/-! ### 1. BMC Symmetry Classes -/

/-- A function `fTilde : ℝ → ℝ → E` is **block-mirror-centrosymmetric (BMC)** with half-periods
`a, b > 0` if it is `2a`-periodic in its first
variable and there exist `g, h : ℝ → ℝ → E` such that on `[0, 2a] × [-b, b]` its four blocks
satisfy `g(φ, θ)`, `h(φ - a, θ)`, `g(φ - a, -θ)`, and `h(φ, -θ)`. -/
def IsBMC {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) : Prop :=
  0 < a ∧ 0 < b ∧ (∀ φ θ : ℝ, fTilde (φ + 2 * a) θ = fTilde φ θ) ∧
    ∃ g h : ℝ → ℝ → E,
      (∀ φ ∈ Set.Icc 0 a, ∀ θ ∈ Set.Icc 0 b, fTilde φ θ = g φ θ) ∧
      (∀ φ ∈ Set.Icc a (2 * a), ∀ θ ∈ Set.Icc 0 b, fTilde φ θ = h (φ - a) θ) ∧
      (∀ φ ∈ Set.Icc a (2 * a), ∀ θ ∈ Set.Icc (-b) 0, fTilde φ θ = g (φ - a) (-θ)) ∧
      (∀ φ ∈ Set.Icc 0 a, ∀ θ ∈ Set.Icc (-b) 0, fTilde φ θ = h φ (-θ))

theorem isBMC_def {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) :
    IsBMC a b fTilde =
      (0 < a ∧ 0 < b ∧ (∀ φ θ : ℝ, fTilde (φ + 2 * a) θ = fTilde φ θ) ∧
        ∃ g h : ℝ → ℝ → E,
          (∀ φ ∈ Set.Icc 0 a, ∀ θ ∈ Set.Icc 0 b, fTilde φ θ = g φ θ) ∧
          (∀ φ ∈ Set.Icc a (2 * a), ∀ θ ∈ Set.Icc 0 b, fTilde φ θ = h (φ - a) θ) ∧
          (∀ φ ∈ Set.Icc a (2 * a), ∀ θ ∈ Set.Icc (-b) 0, fTilde φ θ = g (φ - a) (-θ)) ∧
          (∀ φ ∈ Set.Icc 0 a, ∀ θ ∈ Set.Icc (-b) 0, fTilde φ θ = h φ (-θ))) :=
  rfl

@[simp, grind =]
theorem isBMC_iff {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) :
    IsBMC a b fTilde ↔
      0 < a ∧ 0 < b ∧ (∀ φ θ : ℝ, fTilde (φ + 2 * a) θ = fTilde φ θ) ∧
        ∃ g h : ℝ → ℝ → E,
          (∀ φ ∈ Set.Icc 0 a, ∀ θ ∈ Set.Icc 0 b, fTilde φ θ = g φ θ) ∧
          (∀ φ ∈ Set.Icc a (2 * a), ∀ θ ∈ Set.Icc 0 b, fTilde φ θ = h (φ - a) θ) ∧
          (∀ φ ∈ Set.Icc a (2 * a), ∀ θ ∈ Set.Icc (-b) 0, fTilde φ θ = g (φ - a) (-θ)) ∧
          (∀ φ ∈ Set.Icc 0 a, ∀ θ ∈ Set.Icc (-b) 0, fTilde φ θ = h φ (-θ)) :=
  Iff.rfl

/-- A BMC function `fTilde` is **BMC-I** (`\label{def:BMCfunction}` (1)) if it is `2b`-periodic
in its second variable and constant when its second variable is `0` or `b`. -/
def IsBMCI {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) : Prop :=
  IsBMC a b fTilde ∧
    (∀ φ θ : ℝ, fTilde φ (θ + 2 * b) = fTilde φ θ) ∧
    (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0) ∧
    (∀ φ : ℝ, fTilde φ b = fTilde 0 b)

theorem isBMCI_def {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) :
    IsBMCI a b fTilde =
      (IsBMC a b fTilde ∧
        (∀ φ θ : ℝ, fTilde φ (θ + 2 * b) = fTilde φ θ) ∧
        (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0) ∧
        (∀ φ : ℝ, fTilde φ b = fTilde 0 b)) :=
  rfl

@[simp, grind =]
theorem isBMCI_iff {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) :
    IsBMCI a b fTilde ↔
      IsBMC a b fTilde ∧
        (∀ φ θ : ℝ, fTilde φ (θ + 2 * b) = fTilde φ θ) ∧
        (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0) ∧
        (∀ φ : ℝ, fTilde φ b = fTilde 0 b) :=
  Iff.rfl

/-- A BMC function `fTilde` is **BMC-II** (`\label{def:BMCfunction}` (2)) if it is constant when
its second variable is `0`. -/
def IsBMCII {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) : Prop :=
  IsBMC a b fTilde ∧ (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0)

theorem isBMCII_def {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) :
    IsBMCII a b fTilde = (IsBMC a b fTilde ∧ (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0)) :=
  rfl

@[simp, grind =]
theorem isBMCII_iff {E : Type*} (a b : ℝ) (fTilde : ℝ → ℝ → E) :
    IsBMCII a b fTilde ↔ IsBMC a b fTilde ∧ (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0) :=
  Iff.rfl

/-- Every spherical pullback `sphPullback F` is a BMC-I function with `a = b = π`. -/
theorem isBMCI_sphPullback {E : Type*} (F : Sphere2 → E) :
    IsBMCI Real.pi Real.pi (sphPullback F) := by
  refine ⟨⟨Real.pi_pos, Real.pi_pos, sphPullback_periodic_phi F,
      dfsBlockG Real.pi (sphPullback F), dfsBlockH Real.pi (sphPullback F), ?_⟩,
    sphPullback_periodic_theta F, sphPullback_zero F, sphPullback_pi F⟩
  refine ⟨fun φ _ θ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro φ _ θ _
    simp only [dfsBlockH_apply]
    have h : φ - Real.pi + Real.pi = φ := by ring
    rw [h]
  · intro φ _ θ _
    simp only [dfsBlockG_apply]
    have h := sphPullback_glide F (φ - Real.pi) (-θ)
    have ha : φ - Real.pi + Real.pi = φ := by ring
    rw [ha, neg_neg] at h
    exact h
  · intro φ _ θ _
    simp only [dfsBlockH_apply]
    exact (sphPullback_glide F φ θ).symm

/-- Every disk pullback `diskPullback F` is a BMC-II function with `a = π` and `b = 1`. -/
theorem isBMCII_diskPullback {E : Type*} (F : UnitDisk2 → E) :
    IsBMCII Real.pi 1 (diskPullback F) := by
  refine ⟨⟨Real.pi_pos, one_pos, diskPullback_periodic_phi F,
      dfsBlockG Real.pi (diskPullback F), dfsBlockH Real.pi (diskPullback F), ?_⟩,
    diskPullback_zero F⟩
  refine ⟨fun φ _ ρ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro φ _ ρ _
    simp only [dfsBlockH_apply]
    have h : φ - Real.pi + Real.pi = φ := by ring
    rw [h]
  · intro φ _ ρ _
    simp only [dfsBlockG_apply]
    have h := diskPullback_glide F (φ - Real.pi) (-ρ)
    have ha : φ - Real.pi + Real.pi = φ := by ring
    rw [ha, neg_neg] at h
    exact h
  · intro φ _ ρ _
    simp only [dfsBlockH_apply]
    exact (diskPullback_glide F φ ρ).symm

/-! ### 2. Parity Decomposition and Lemmas 1 & 2 -/

/-- Even (`π`-periodic) part $f^+(\phi, \theta) = \frac{1}{2}(f(\phi, \theta) + f(\phi + \pi,
\theta))$ in the azimuthal coordinate. -/
noncomputable def dfsEvenPart {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (φ θ : ℝ) : E :=
  (1 / 2 : ℝ) • (f φ θ + f (φ + Real.pi) θ)

/-- Odd (`π`-antiperiodic) part $f^-(\phi, \theta) = \frac{1}{2}(f(\phi, \theta) -
f(\phi + \pi, \theta))$ in the azimuthal coordinate. -/
noncomputable def dfsOddPart {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (φ θ : ℝ) : E :=
  (1 / 2 : ℝ) • (f φ θ - f (φ + Real.pi) θ)

theorem dfsEvenPart_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsEvenPart f φ θ = (1 / 2 : ℝ) • (f φ θ + f (φ + Real.pi) θ) :=
  rfl

theorem dfsOddPart_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsOddPart f φ θ = (1 / 2 : ℝ) • (f φ θ - f (φ + Real.pi) θ) :=
  rfl

/-- Additive reconstruction $f(\phi, \theta) = f^-(\phi, \theta) + f^+(\phi, \theta)$. -/
theorem dfsOddPart_add_dfsEvenPart {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (φ θ : ℝ) :
    dfsOddPart f φ θ + dfsEvenPart f φ θ = f φ θ := by
  rw [dfsOddPart_def, dfsEvenPart_def, ← smul_add]
  have h : (f φ θ - f (φ + Real.pi) θ) + (f φ θ + f (φ + Real.pi) θ) = (2 : ℝ) • f φ θ := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- `dfsEvenPart f` is `π`-periodic in `φ` whenever `f` is `2π`-periodic in `φ`. -/
theorem dfsEvenPart_add_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (hper : ∀ φ θ : ℝ, f (φ + 2 * Real.pi) θ = f φ θ) (φ θ : ℝ) :
    dfsEvenPart f (φ + Real.pi) θ = dfsEvenPart f φ θ := by
  rw [dfsEvenPart_def, dfsEvenPart_def]
  have h2 : φ + Real.pi + Real.pi = φ + 2 * Real.pi := by ring
  rw [h2, hper, add_comm]

/-- `dfsOddPart f` is `π`-antiperiodic in `φ` whenever `f` is `2π`-periodic in `φ`. -/
theorem dfsOddPart_add_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → ℝ → E) (hper : ∀ φ θ : ℝ, f (φ + 2 * Real.pi) θ = f φ θ) (φ θ : ℝ) :
    dfsOddPart f (φ + Real.pi) θ = -dfsOddPart f φ θ := by
  rw [dfsOddPart_def, dfsOddPart_def, ← smul_neg]
  have h2 : φ + Real.pi + Real.pi = φ + 2 * Real.pi := by ring
  rw [h2, hper, neg_sub]

/-- General vector-space version of Lemma 1: if `f = fMinus + fPlus` with
`fMinus` odd, `2π`-periodic in `θ`, and `π`-antiperiodic in `φ`, and `fPlus` even, `2π`-periodic
in `θ`, and `π`-periodic in `φ`, then `dfsSphereExtend f` is a BMC function satisfying
`dfsSphereExtend f = f` everywhere. -/
theorem isBMC_dfsSphereExtend_of_parity {E : Type*} [AddCommGroup E]
    (f fMinus fPlus : ℝ → ℝ → E)
    (hadd : ∀ φ θ : ℝ, f φ θ = fMinus φ θ + fPlus φ θ)
    (hMinus_odd : ∀ φ θ : ℝ, fMinus φ (-θ) = -fMinus φ θ)
    (hMinus_per_θ : ∀ φ θ : ℝ, fMinus φ (θ + 2 * Real.pi) = fMinus φ θ)
    (hMinus_anti_φ : ∀ φ θ : ℝ, fMinus (φ + Real.pi) θ = -fMinus φ θ)
    (hPlus_even : ∀ φ θ : ℝ, fPlus φ (-θ) = fPlus φ θ)
    (hPlus_per_θ : ∀ φ θ : ℝ, fPlus φ (θ + 2 * Real.pi) = fPlus φ θ)
    (hPlus_per_φ : ∀ φ θ : ℝ, fPlus (φ + Real.pi) θ = fPlus φ θ) :
    IsBMC Real.pi Real.pi (dfsSphereExtend f) ∧
      (∀ φ θ : ℝ, dfsSphereExtend f φ θ = f φ θ) := by
  have hper_φ : ∀ φ θ : ℝ, f (φ + 2 * Real.pi) θ = f φ θ := by
    intro φ θ
    have h2 : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [hadd, h2, hMinus_anti_φ, hMinus_anti_φ, neg_neg, hPlus_per_φ, hPlus_per_φ, ← hadd]
  have hper_θ : ∀ φ θ : ℝ, f φ (θ + 2 * Real.pi) = f φ θ := by
    intro φ θ
    rw [hadd, hMinus_per_θ, hPlus_per_θ, ← hadd]
  have hglide : ∀ φ θ : ℝ, f (φ + Real.pi) (-θ) = f φ θ := by
    intro φ θ
    rw [hadd, hMinus_anti_φ, hMinus_odd, neg_neg, hPlus_per_φ, hPlus_even, ← hadd]
  have hext : ∀ φ θ : ℝ, dfsSphereExtend f φ θ = f φ θ :=
    dfsSphereExtend_eq_self f hper_φ hper_θ hglide
  refine ⟨⟨Real.pi_pos, Real.pi_pos, dfsSphereExtend_periodic_phi f,
      dfsBlockG Real.pi f, dfsBlockH Real.pi f, ?_⟩, hext⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ _ θ _
    rw [hext, dfsBlockG_apply]
  · intro φ _ θ _
    rw [hext, dfsBlockH_apply]
    have h : φ - Real.pi + Real.pi = φ := by ring
    rw [h]
  · intro φ _ θ _
    rw [hext, dfsBlockG_apply]
    have h := hglide (φ - Real.pi) (-θ)
    have ha : φ - Real.pi + Real.pi = φ := by ring
    rw [ha, neg_neg] at h
    exact h
  · intro φ _ θ _
    rw [hext, dfsBlockH_apply]
    exact (hglide φ θ).symm

/-- General vector-space version of Lemma 1 (`\label{lemma:bmcI}`, BMC-I conclusion): under the
parity/periodicity hypotheses of `isBMC_dfsSphereExtend_of_parity`, if additionally `fPlus` is
constant along `θ = 0` and `θ = π`, then `dfsSphereExtend f` is a BMC-I function. -/
theorem isBMCI_dfsSphereExtend_of_parity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f fMinus fPlus : ℝ → ℝ → E)
    (hadd : ∀ φ θ : ℝ, f φ θ = fMinus φ θ + fPlus φ θ)
    (hMinus_odd : ∀ φ θ : ℝ, fMinus φ (-θ) = -fMinus φ θ)
    (hMinus_per_θ : ∀ φ θ : ℝ, fMinus φ (θ + 2 * Real.pi) = fMinus φ θ)
    (hMinus_anti_φ : ∀ φ θ : ℝ, fMinus (φ + Real.pi) θ = -fMinus φ θ)
    (hPlus_even : ∀ φ θ : ℝ, fPlus φ (-θ) = fPlus φ θ)
    (hPlus_per_θ : ∀ φ θ : ℝ, fPlus φ (θ + 2 * Real.pi) = fPlus φ θ)
    (hPlus_per_φ : ∀ φ θ : ℝ, fPlus (φ + Real.pi) θ = fPlus φ θ)
    (hPlus_zero : ∀ φ : ℝ, fPlus φ 0 = fPlus 0 0)
    (hPlus_pi : ∀ φ : ℝ, fPlus φ Real.pi = fPlus 0 Real.pi) :
    IsBMCI Real.pi Real.pi (dfsSphereExtend f) ∧
      (∀ φ θ : ℝ, dfsSphereExtend f φ θ = f φ θ) := by
  obtain ⟨hbmc, hext⟩ := isBMC_dfsSphereExtend_of_parity f fMinus fPlus hadd
    hMinus_odd hMinus_per_θ hMinus_anti_φ hPlus_even hPlus_per_θ hPlus_per_φ
  have hMinus_zero : ∀ φ : ℝ, fMinus φ 0 = 0 := by
    intro φ
    have h0 := hMinus_odd φ 0
    rw [neg_zero] at h0
    have h2 : (2 : ℝ) • fMinus φ 0 = 0 := by
      rw [two_smul]
      nth_rw 2 [h0]
      exact add_neg_cancel _
    have h1 := congrArg ((1 / 2 : ℝ) • ·) h2
    simpa [smul_smul] using h1
  have hMinus_pi : ∀ φ : ℝ, fMinus φ Real.pi = 0 := by
    intro φ
    have h1 := hMinus_odd φ Real.pi
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h3 := hMinus_per_θ φ (-Real.pi)
    rw [h2, h1] at h3
    have h4 : (2 : ℝ) • fMinus φ Real.pi = 0 := by
      rw [two_smul]
      nth_rw 2 [h3]
      exact add_neg_cancel _
    have h5 := congrArg ((1 / 2 : ℝ) • ·) h4
    simpa [smul_smul] using h5
  refine ⟨⟨hbmc, dfsSphereExtend_periodic_theta f, ?_, ?_⟩, hext⟩
  · intro φ
    rw [hext, hext, hadd, hadd, hMinus_zero φ, hMinus_zero 0, zero_add, zero_add, hPlus_zero φ]
  · intro φ
    rw [hext, hext, hadd, hadd, hMinus_pi φ, hMinus_pi 0, zero_add, zero_add, hPlus_pi φ]

/-- Complex-valued paper statement of Lemma 1 (`\label{lemma:bmcI}`, BMC part). -/
theorem isBMC_dfsSphereExtend_complex (f : ℝ → ℝ → ℂ)
    (hadd : ∀ φ θ : ℝ, f φ θ = dfsOddPart f φ θ + dfsEvenPart f φ θ)
    (hMinus_odd : ∀ φ θ : ℝ, dfsOddPart f φ (-θ) = -dfsOddPart f φ θ)
    (hMinus_per_θ : ∀ φ θ : ℝ, dfsOddPart f φ (θ + 2 * Real.pi) = dfsOddPart f φ θ)
    (hMinus_anti_φ : ∀ φ θ : ℝ, dfsOddPart f (φ + Real.pi) θ = -dfsOddPart f φ θ)
    (hPlus_even : ∀ φ θ : ℝ, dfsEvenPart f φ (-θ) = dfsEvenPart f φ θ)
    (hPlus_per_θ : ∀ φ θ : ℝ, dfsEvenPart f φ (θ + 2 * Real.pi) = dfsEvenPart f φ θ)
    (hPlus_per_φ : ∀ φ θ : ℝ, dfsEvenPart f (φ + Real.pi) θ = dfsEvenPart f φ θ) :
    IsBMC Real.pi Real.pi (dfsSphereExtend f) :=
  (isBMC_dfsSphereExtend_of_parity f (dfsOddPart f) (dfsEvenPart f) hadd
    hMinus_odd hMinus_per_θ hMinus_anti_φ hPlus_even hPlus_per_θ hPlus_per_φ).1

/-- Complex-valued paper statement of Lemma 1 (`\label{lemma:bmcI}`, BMC-I part). -/
theorem isBMCI_dfsSphereExtend_complex (f : ℝ → ℝ → ℂ)
    (hadd : ∀ φ θ : ℝ, f φ θ = dfsOddPart f φ θ + dfsEvenPart f φ θ)
    (hMinus_odd : ∀ φ θ : ℝ, dfsOddPart f φ (-θ) = -dfsOddPart f φ θ)
    (hMinus_per_θ : ∀ φ θ : ℝ, dfsOddPart f φ (θ + 2 * Real.pi) = dfsOddPart f φ θ)
    (hMinus_anti_φ : ∀ φ θ : ℝ, dfsOddPart f (φ + Real.pi) θ = -dfsOddPart f φ θ)
    (hPlus_even : ∀ φ θ : ℝ, dfsEvenPart f φ (-θ) = dfsEvenPart f φ θ)
    (hPlus_per_θ : ∀ φ θ : ℝ, dfsEvenPart f φ (θ + 2 * Real.pi) = dfsEvenPart f φ θ)
    (hPlus_per_φ : ∀ φ θ : ℝ, dfsEvenPart f (φ + Real.pi) θ = dfsEvenPart f φ θ)
    (hPlus_zero : ∀ φ : ℝ, dfsEvenPart f φ 0 = dfsEvenPart f 0 0)
    (hPlus_pi : ∀ φ : ℝ, dfsEvenPart f φ Real.pi = dfsEvenPart f 0 Real.pi) :
    IsBMCI Real.pi Real.pi (dfsSphereExtend f) :=
  (isBMCI_dfsSphereExtend_of_parity f (dfsOddPart f) (dfsEvenPart f) hadd
    hMinus_odd hMinus_per_θ hMinus_anti_φ hPlus_even hPlus_per_θ hPlus_per_φ
    hPlus_zero hPlus_pi).1

/-- General vector-space version of Lemma 2: if `f = fMinus + fPlus` with
`fMinus` odd in `ρ` and `π`-antiperiodic in `φ`, and `fPlus` even in `ρ` and `π`-periodic in `φ`,
then `dfsDiskExtend f` is a BMC function with `a = π`, `b = 1`, and `dfsDiskExtend f = f`. -/
theorem isBMC_dfsDiskExtend_of_parity {E : Type*} [AddCommGroup E]
    (f fMinus fPlus : ℝ → ℝ → E)
    (hadd : ∀ φ ρ : ℝ, f φ ρ = fMinus φ ρ + fPlus φ ρ)
    (hMinus_odd : ∀ φ ρ : ℝ, fMinus φ (-ρ) = -fMinus φ ρ)
    (hMinus_anti_φ : ∀ φ ρ : ℝ, fMinus (φ + Real.pi) ρ = -fMinus φ ρ)
    (hPlus_even : ∀ φ ρ : ℝ, fPlus φ (-ρ) = fPlus φ ρ)
    (hPlus_per_φ : ∀ φ ρ : ℝ, fPlus (φ + Real.pi) ρ = fPlus φ ρ) :
    IsBMC Real.pi 1 (dfsDiskExtend f) ∧
      (∀ φ ρ : ℝ, dfsDiskExtend f φ ρ = f φ ρ) := by
  have hper_φ : ∀ φ ρ : ℝ, f (φ + 2 * Real.pi) ρ = f φ ρ := by
    intro φ ρ
    have h2 : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [hadd, h2, hMinus_anti_φ, hMinus_anti_φ, neg_neg, hPlus_per_φ, hPlus_per_φ, ← hadd]
  have hglide : ∀ φ ρ : ℝ, f (φ + Real.pi) (-ρ) = f φ ρ := by
    intro φ ρ
    rw [hadd, hMinus_anti_φ, hMinus_odd, neg_neg, hPlus_per_φ, hPlus_even, ← hadd]
  have hext : ∀ φ ρ : ℝ, dfsDiskExtend f φ ρ = f φ ρ :=
    dfsDiskExtend_eq_self f hper_φ hglide
  refine ⟨⟨Real.pi_pos, one_pos, dfsDiskExtend_periodic_phi f,
      dfsBlockG Real.pi f, dfsBlockH Real.pi f, ?_⟩, hext⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ _ ρ _
    rw [hext, dfsBlockG_apply]
  · intro φ _ ρ _
    rw [hext, dfsBlockH_apply]
    have h : φ - Real.pi + Real.pi = φ := by ring
    rw [h]
  · intro φ _ ρ _
    rw [hext, dfsBlockG_apply]
    have h := hglide (φ - Real.pi) (-ρ)
    have ha : φ - Real.pi + Real.pi = φ := by ring
    rw [ha, neg_neg] at h
    exact h
  · intro φ _ ρ _
    rw [hext, dfsBlockH_apply]
    exact (hglide φ ρ).symm

/-- General vector-space version of Lemma 2 (`\label{lemma:bmcII}`, BMC-II conclusion): under the
parity/periodicity hypotheses of `isBMC_dfsDiskExtend_of_parity`, if additionally `fPlus` is
constant along `ρ = 0`, then `dfsDiskExtend f` is a BMC-II function. -/
theorem isBMCII_dfsDiskExtend_of_parity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f fMinus fPlus : ℝ → ℝ → E)
    (hadd : ∀ φ ρ : ℝ, f φ ρ = fMinus φ ρ + fPlus φ ρ)
    (hMinus_odd : ∀ φ ρ : ℝ, fMinus φ (-ρ) = -fMinus φ ρ)
    (hMinus_anti_φ : ∀ φ ρ : ℝ, fMinus (φ + Real.pi) ρ = -fMinus φ ρ)
    (hPlus_even : ∀ φ ρ : ℝ, fPlus φ (-ρ) = fPlus φ ρ)
    (hPlus_per_φ : ∀ φ ρ : ℝ, fPlus (φ + Real.pi) ρ = fPlus φ ρ)
    (hPlus_zero : ∀ φ : ℝ, fPlus φ 0 = fPlus 0 0) :
    IsBMCII Real.pi 1 (dfsDiskExtend f) ∧
      (∀ φ ρ : ℝ, dfsDiskExtend f φ ρ = f φ ρ) := by
  obtain ⟨hbmc, hext⟩ := isBMC_dfsDiskExtend_of_parity f fMinus fPlus hadd
    hMinus_odd hMinus_anti_φ hPlus_even hPlus_per_φ
  have hMinus_zero : ∀ φ : ℝ, fMinus φ 0 = 0 := by
    intro φ
    have h0 := hMinus_odd φ 0
    rw [neg_zero] at h0
    have h2 : (2 : ℝ) • fMinus φ 0 = 0 := by
      rw [two_smul]
      nth_rw 2 [h0]
      exact add_neg_cancel _
    have h1 := congrArg ((1 / 2 : ℝ) • ·) h2
    simpa [smul_smul] using h1
  refine ⟨⟨hbmc, ?_⟩, hext⟩
  intro φ
  rw [hext, hext, hadd, hadd, hMinus_zero φ, hMinus_zero 0, zero_add, zero_add, hPlus_zero φ]

/-- Complex-valued paper statement of Lemma 2 (`\label{lemma:bmcII}`, BMC part). -/
theorem isBMC_dfsDiskExtend_complex (f : ℝ → ℝ → ℂ)
    (hadd : ∀ φ ρ : ℝ, f φ ρ = dfsOddPart f φ ρ + dfsEvenPart f φ ρ)
    (hMinus_odd : ∀ φ ρ : ℝ, dfsOddPart f φ (-ρ) = -dfsOddPart f φ ρ)
    (hMinus_anti_φ : ∀ φ ρ : ℝ, dfsOddPart f (φ + Real.pi) ρ = -dfsOddPart f φ ρ)
    (hPlus_even : ∀ φ ρ : ℝ, dfsEvenPart f φ (-ρ) = dfsEvenPart f φ ρ)
    (hPlus_per_φ : ∀ φ ρ : ℝ, dfsEvenPart f (φ + Real.pi) ρ = dfsEvenPart f φ ρ) :
    IsBMC Real.pi 1 (dfsDiskExtend f) :=
  (isBMC_dfsDiskExtend_of_parity f (dfsOddPart f) (dfsEvenPart f) hadd
    hMinus_odd hMinus_anti_φ hPlus_even hPlus_per_φ).1

/-- Complex-valued paper statement of Lemma 2 (`\label{lemma:bmcII}`, BMC-II part). -/
theorem isBMCII_dfsDiskExtend_complex (f : ℝ → ℝ → ℂ)
    (hadd : ∀ φ ρ : ℝ, f φ ρ = dfsOddPart f φ ρ + dfsEvenPart f φ ρ)
    (hMinus_odd : ∀ φ ρ : ℝ, dfsOddPart f φ (-ρ) = -dfsOddPart f φ ρ)
    (hMinus_anti_φ : ∀ φ ρ : ℝ, dfsOddPart f (φ + Real.pi) ρ = -dfsOddPart f φ ρ)
    (hPlus_even : ∀ φ ρ : ℝ, dfsEvenPart f φ (-ρ) = dfsEvenPart f φ ρ)
    (hPlus_per_φ : ∀ φ ρ : ℝ, dfsEvenPart f (φ + Real.pi) ρ = dfsEvenPart f φ ρ)
    (hPlus_zero : ∀ φ : ℝ, dfsEvenPart f φ 0 = dfsEvenPart f 0 0) :
    IsBMCII Real.pi 1 (dfsDiskExtend f) :=
  (isBMCII_dfsDiskExtend_of_parity f (dfsOddPart f) (dfsEvenPart f) hadd
    hMinus_odd hMinus_anti_φ hPlus_even hPlus_per_φ hPlus_zero).1

/-! ### 3. Topological Quotient Descent to `C(Sphere2, E)` and `C(UnitDisk2, E)` -/

/-- Equality of `fTilde φ₁ y = fTilde φ₂ y` whenever `(cos φ₁, sin φ₁) = (cos φ₂, sin φ₂)` and
`φ₁, φ₂ ∈ [0, 2π]` for a `2π`-periodic function in `φ`. -/
private theorem eq_of_cos_sin_eq_of_mem_Icc {E : Type*} (fTilde : ℝ → ℝ → E)
    (hper_φ : ∀ φ θ : ℝ, fTilde (φ + 2 * Real.pi) θ = fTilde φ θ)
    {φ₁ φ₂ y : ℝ} (hφ₁ : φ₁ ∈ Set.Icc 0 (2 * Real.pi)) (hφ₂ : φ₂ ∈ Set.Icc 0 (2 * Real.pi))
    (hcos : Real.cos φ₁ = Real.cos φ₂) (hsin : Real.sin φ₁ = Real.sin φ₂) :
    fTilde φ₁ y = fTilde φ₂ y := by
  have hsin_sub : Real.sin (φ₁ - φ₂) = 0 := by
    rw [Real.sin_sub, hsin, hcos]
    ring
  have hcos_sub : Real.cos (φ₁ - φ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq φ₂
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  have hdiff_bounds : -(2 * Real.pi) ≤ φ₁ - φ₂ ∧ φ₁ - φ₂ ≤ 2 * Real.pi :=
    ⟨by linarith [hφ₁.1, hφ₂.2], by linarith [hφ₁.2, hφ₂.1]⟩
  have hk_real_low : (-2 : ℝ) ≤ (k : ℝ) := by
    nlinarith [Real.pi_pos, hk, hdiff_bounds.1]
  have hk_real_high : (k : ℝ) ≤ (2 : ℝ) := by
    nlinarith [Real.pi_pos, hk, hdiff_bounds.2]
  have hk1 : (-2 : ℤ) ≤ k := by exact_mod_cast hk_real_low
  have hk2 : k ≤ (2 : ℤ) := by exact_mod_cast hk_real_high
  have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · have hk' : (-2 : ℝ) * Real.pi = φ₁ - φ₂ := by simpa using hk
    have hφ_eq : φ₁ = φ₂ - 2 * Real.pi := by linarith
    rw [hφ_eq]
    have h1 := hper_φ (φ₂ - 2 * Real.pi) y
    have ha : φ₂ - 2 * Real.pi + 2 * Real.pi = φ₂ := by ring
    rw [ha] at h1
    exact h1.symm
  · exfalso
    have hk' : (-1 : ℝ) * Real.pi = φ₁ - φ₂ := by simpa using hk
    have hpi_neg : φ₁ - φ₂ = -Real.pi := by linarith
    rw [hpi_neg, Real.cos_neg, Real.cos_pi] at hcos_sub
    norm_num at hcos_sub
  · have hk' : (0 : ℝ) * Real.pi = φ₁ - φ₂ := by simpa using hk
    have hφ_eq : φ₁ = φ₂ := by linarith
    rw [hφ_eq]
  · exfalso
    have hk' : (1 : ℝ) * Real.pi = φ₁ - φ₂ := by simpa using hk
    have hpi_pos : φ₁ - φ₂ = Real.pi := by linarith
    rw [hpi_pos, Real.cos_pi] at hcos_sub
    norm_num at hcos_sub
  · have hk' : (2 : ℝ) * Real.pi = φ₁ - φ₂ := by simpa using hk
    have hφ_eq : φ₁ = φ₂ + 2 * Real.pi := by linarith
    rw [hφ_eq, hper_φ]

/-- Every `IsBMCI Real.pi Real.pi` function `fTilde : ℝ → ℝ → E` satisfies global
glide-reflection and pole-constancy identities. -/
private theorem isBMCI_pi_pi_invariants {E : Type*} (fTilde : ℝ → ℝ → E)
    (hbmc : IsBMCI Real.pi Real.pi fTilde) :
    (∀ φ θ : ℝ, fTilde (φ + 2 * Real.pi) θ = fTilde φ θ) ∧
    (∀ φ θ : ℝ, fTilde φ (θ + 2 * Real.pi) = fTilde φ θ) ∧
    (∀ φ θ : ℝ, fTilde (φ + Real.pi) (-θ) = fTilde φ θ) ∧
    (∀ φ : ℝ, fTilde φ 0 = fTilde 0 0) ∧
    (∀ φ : ℝ, fTilde φ Real.pi = fTilde 0 Real.pi) := by
  rcases hbmc with ⟨⟨_, _, hper_φ, g, h, hq1, hq2, hq3, hq4⟩, hper_θ, hzero, hpi⟩
  have hglide_fund : ∀ φ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ ∈ Set.Icc 0 Real.pi,
      fTilde (φ + Real.pi) (-θ) = fTilde φ θ := by
    intro φ hφ θ hθ
    rcases le_total φ Real.pi with hφpi | hpiφ
    · have hφ_pi : φ + Real.pi ∈ Set.Icc Real.pi (2 * Real.pi) :=
        ⟨by linarith [hφ.1], by linarith⟩
      have hmθ : -θ ∈ Set.Icc (-Real.pi) 0 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      rw [hq3 (φ + Real.pi) hφ_pi (-θ) hmθ, hq1 φ ⟨hφ.1, hφpi⟩ θ hθ]
      have ha : φ + Real.pi - Real.pi = φ := by ring
      have hb : -(-θ) = θ := by ring
      rw [ha, hb]
    · have hφ_sub : φ - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hφ.2]⟩
      have hmθ : -θ ∈ Set.Icc (-Real.pi) 0 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hper1 : fTilde (φ + Real.pi) (-θ) = fTilde (φ - Real.pi) (-θ) := by
        have h1 := hper_φ (φ - Real.pi) (-θ)
        have ha : φ - Real.pi + 2 * Real.pi = φ + Real.pi := by ring
        rw [ha] at h1
        exact h1
      rw [hper1, hq4 (φ - Real.pi) hφ_sub (-θ) hmθ, hq2 φ ⟨hpiφ, hφ.2⟩ θ hθ, neg_neg]
  have hglide_strip : ∀ φ : ℝ, ∀ θ ∈ Set.Icc 0 Real.pi,
      fTilde (φ + Real.pi) (-θ) = fTilde φ θ := by
    intro φ θ hθ
    obtain ⟨kφ, hkφ⟩ := modTwoPi_eq_sub_int φ
    have hφ_mem : modTwoPi φ ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨(modTwoPi_mem_Ico φ).1, (modTwoPi_mem_Ico φ).2.le⟩
    have h1 := hglide_fund (modTwoPi φ) hφ_mem θ hθ
    have hs1 : fTilde (modTwoPi φ) θ = fTilde φ θ := by
      rw [hkφ]
      have ha : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha, periodic_int_phi fTilde hper_φ]
    have hs2 : fTilde (modTwoPi φ + Real.pi) (-θ) = fTilde (φ + Real.pi) (-θ) := by
      rw [hkφ]
      have ha : φ - (kφ : ℝ) * (2 * Real.pi) + Real.pi =
          (φ + Real.pi) + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [ha, periodic_int_phi fTilde hper_φ]
    rw [hs1, hs2] at h1
    exact h1
  have hglide : ∀ φ θ : ℝ, fTilde (φ + Real.pi) (-θ) = fTilde φ θ := by
    intro φ θ
    obtain ⟨kθ, hkθ⟩ := modTwoPiSymm_eq_sub_int θ
    have hθ_mem := modTwoPiSymm_mem_Ico θ
    have hθ_shift : fTilde (φ + Real.pi) (-θ) = fTilde (φ + Real.pi) (-modTwoPiSymm θ) ∧
        fTilde φ θ = fTilde φ (modTwoPiSymm θ) := by
      refine ⟨?_, ?_⟩
      · rw [hkθ]
        have ha : -(θ - (kθ : ℝ) * (2 * Real.pi)) =
            (-θ) + (kθ : ℝ) * (2 * Real.pi) := by ring
        rw [ha, periodic_int_theta fTilde hper_θ]
      · rw [hkθ]
        have ha : θ - (kθ : ℝ) * (2 * Real.pi) = θ + ((-kθ : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [ha, periodic_int_theta fTilde hper_θ]
    rw [hθ_shift.1, hθ_shift.2]
    rcases le_total 0 (modTwoPiSymm θ) with hpos | hneg
    · exact hglide_strip φ (modTwoPiSymm θ) ⟨hpos, hθ_mem.2.le⟩
    · have hm_mem : -modTwoPiSymm θ ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith, by linarith [hθ_mem.1]⟩
      have hg := hglide_strip (φ + Real.pi) (-modTwoPiSymm θ) hm_mem
      have ha : φ + Real.pi + Real.pi = φ + 2 * Real.pi := by ring
      rw [neg_neg, ha, hper_φ] at hg
      exact hg.symm
  exact ⟨hper_φ, hper_θ, hglide, hzero, hpi⟩

/-- Descent to `C(Sphere2, E)` (`paper.tex:502`): every continuous function `fTilde : ℝ → ℝ → E`
satisfying `IsBMCI Real.pi Real.pi fTilde` descends to a unique continuous function
`F : C(Sphere2, E)` with `F (sphToSphere φ θ) = fTilde φ θ` for all `(φ, θ)`. -/
theorem existsUnique_continuousMap_sphere2_of_isBMCI {E : Type*} [TopologicalSpace E]
    (fTilde : ℝ → ℝ → E) (hf_cont : Continuous (fun p : ℝ × ℝ ↦ fTilde p.1 p.2))
    (hbmc : IsBMCI Real.pi Real.pi fTilde) :
    ∃! F : C(Sphere2, E), ∀ φ θ : ℝ, F (sphToSphere φ θ) = fTilde φ θ := by
  obtain ⟨hper_φ, hper_θ, hglide, hzero, hpi⟩ := isBMCI_pi_pi_invariants fTilde hbmc
  let πS : C((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi), Sphere2) :=
    ⟨fun p ↦ sphToSphere p.1.1 p.1.2, continuous_sphToSphere.comp continuous_subtype_val⟩
  have hπS_quot : Topology.IsQuotientMap πS := isQuotientMap_sphToSphere_Icc
  let gIcc : C((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi), E) :=
    ⟨fun p ↦ fTilde p.1.1 p.1.2, hf_cont.comp continuous_subtype_val⟩
  have hfactors_Icc : Function.FactorsThrough gIcc πS := by
    rintro ⟨⟨φ₁, θ₁⟩, ⟨hφ₁, hθ₁⟩⟩ ⟨⟨φ₂, θ₂⟩, ⟨hφ₂, hθ₂⟩⟩ hsph
    dsimp only [ContinuousMap.coe_mk, πS, gIcc] at hsph ⊢
    have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
      have h2 := congrArg
        (fun x : Sphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) hsph
      simpa [coe_sphToSphere] using h2
    have hθ_eq : θ₁ = θ₂ := by
      have hθ₁' : 0 ≤ θ₁ ∧ θ₁ ≤ Real.pi := hθ₁
      have hθ₂' : 0 ≤ θ₂ ∧ θ₂ ≤ Real.pi := hθ₂
      rw [← Real.arccos_cos hθ₁'.1 hθ₁'.2,
        ← Real.arccos_cos hθ₂'.1 hθ₂'.2, hcos_eq]
    subst hθ_eq
    rcases eq_or_ne θ₁ 0 with rfl | hθ_ne0
    · rw [hzero φ₁, hzero φ₂]
    · rcases eq_or_ne θ₁ Real.pi with rfl | hθ_nepi
      · rw [hpi φ₁, hpi φ₂]
      · have hθ_pos : 0 < Real.sin θ₁ :=
          Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ₁.1 (Ne.symm hθ_ne0))
            (lt_of_le_of_ne hθ₁.2 hθ_nepi)
        have hcos_φ : Real.cos φ₁ = Real.cos φ₂ := by
          have h0 := congrArg (fun x : Sphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) hsph
          simp only [coe_sphToSphere, sphPoint_apply_zero] at h0
          exact mul_right_cancel₀ hθ_pos.ne' h0
        have hsin_φ : Real.sin φ₁ = Real.sin φ₂ := by
          have h1 := congrArg (fun x : Sphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 1) hsph
          simp only [coe_sphToSphere, sphPoint_apply_one] at h1
          exact mul_right_cancel₀ hθ_pos.ne' h1
        exact eq_of_cos_sin_eq_of_mem_Icc fTilde hper_φ hφ₁ hφ₂ hcos_φ hsin_φ
  let F : C(Sphere2, E) := hπS_quot.lift gIcc hfactors_Icc
  have hF_Icc : ∀ φ θ : ℝ, (φ, θ) ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi →
      F (sphToSphere φ θ) = fTilde φ θ := by
    intro φ θ hp
    exact congrArg (fun fn ↦ fn ⟨(φ, θ), hp⟩) (hπS_quot.lift_comp gIcc hfactors_Icc)
  refine ⟨F, fun φ θ ↦ ?_, fun G hG ↦ ?_⟩
  · obtain ⟨kφ, hkφ⟩ := modTwoPi_eq_sub_int φ
    obtain ⟨kθ, hkθ⟩ := modTwoPiSymm_eq_sub_int θ
    have hφ_mem : modTwoPi φ ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨(modTwoPi_mem_Ico φ).1, (modTwoPi_mem_Ico φ).2.le⟩
    have hθ_mem := modTwoPiSymm_mem_Ico θ
    have hsph_shift : sphToSphere (modTwoPi φ) (modTwoPiSymm θ) = sphToSphere φ θ := by
      rw [hkφ, hkθ]
      apply Subtype.ext
      simp only [coe_sphToSphere]
      have ha1 : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      have ha2 : θ - (kθ : ℝ) * (2 * Real.pi) = θ + ((-kθ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha1, ha2, periodic_int_phi sphPoint sphPoint_periodic_phi,
        periodic_int_theta sphPoint sphPoint_periodic_theta]
    have hf_shift : fTilde (modTwoPi φ) (modTwoPiSymm θ) = fTilde φ θ := by
      rw [hkφ, hkθ]
      have ha1 : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      have ha2 : θ - (kθ : ℝ) * (2 * Real.pi) = θ + ((-kθ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha1, ha2, periodic_int_phi fTilde hper_φ, periodic_int_theta fTilde hper_θ]
    rw [← hsph_shift, ← hf_shift]
    rcases le_total 0 (modTwoPiSymm θ) with hpos | hneg
    · exact hF_Icc (modTwoPi φ) (modTwoPiSymm θ) ⟨hφ_mem, ⟨hpos, hθ_mem.2.le⟩⟩
    · have hmθ : -modTwoPiSymm θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hθ_mem.1]⟩
      let φ₁ : ℝ := if modTwoPi φ ≤ Real.pi then modTwoPi φ + Real.pi else modTwoPi φ - Real.pi
      have hφ₁_mem : φ₁ ∈ Set.Icc 0 (2 * Real.pi) := by
        dsimp only [φ₁]
        split_ifs with hle
        · exact ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith⟩
        · exact ⟨by linarith, by linarith [hφ_mem.2, Real.pi_pos]⟩
      have hsph_eq : sphToSphere φ₁ (-modTwoPiSymm θ) =
          sphToSphere (modTwoPi φ) (modTwoPiSymm θ) := by
        apply Subtype.ext
        simp only [coe_sphToSphere]
        dsimp only [φ₁]
        split_ifs
        · exact sphPoint_glide (modTwoPi φ) (modTwoPiSymm θ)
        · exact sphPoint_glide_sub (modTwoPi φ) (modTwoPiSymm θ)
      have hf_eq : fTilde φ₁ (-modTwoPiSymm θ) = fTilde (modTwoPi φ) (modTwoPiSymm θ) := by
        dsimp only [φ₁]
        split_ifs
        · exact hglide (modTwoPi φ) (modTwoPiSymm θ)
        · have h1 := hglide (modTwoPi φ - Real.pi) (-modTwoPiSymm θ)
          have ha : modTwoPi φ - Real.pi + Real.pi = modTwoPi φ := by ring
          rw [ha, neg_neg] at h1
          exact h1.symm
      rw [← hsph_eq, ← hf_eq]
      exact hF_Icc φ₁ (-modTwoPiSymm θ) ⟨hφ₁_mem, hmθ⟩
  · ext x
    obtain ⟨⟨φ, θ⟩, hp, rfl⟩ := surjOn_sphToSphere_Icc (Set.mem_univ x)
    rw [hG φ θ, hF_Icc φ θ hp]

/-- Descent to `C(UnitDisk2, E)` (`paper.tex:502`): every continuous function `fTilde : ℝ → ℝ → E`
satisfying `IsBMCII Real.pi 1 fTilde` descends to a unique continuous function `F : C(UnitDisk2, E)`
with `F ⟨polarPoint φ ρ, ...⟩ = fTilde φ ρ` for all `φ : ℝ` and `ρ ∈ [-1, 1]`. -/
theorem existsUnique_continuousMap_unitDisk2_of_isBMCII {E : Type*} [TopologicalSpace E]
    (fTilde : ℝ → ℝ → E) (hf_cont : Continuous (fun p : ℝ × ℝ ↦ fTilde p.1 p.2))
    (hbmc : IsBMCII Real.pi 1 fTilde) :
    ∃! F : C(UnitDisk2, E), ∀ (φ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1),
      F ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ = fTilde φ ρ := by
  rcases hbmc with ⟨⟨_, _, hper_φ, g, h, hq1, hq2, hq3, hq4⟩, hzero⟩
  have hglide_fund : ∀ φ ∈ Set.Icc 0 (2 * Real.pi), ∀ ρ ∈ Set.Icc 0 1,
      fTilde (φ + Real.pi) (-ρ) = fTilde φ ρ := by
    intro φ hφ ρ hρ
    rcases le_total φ Real.pi with hφpi | hpiφ
    · have hφ_pi : φ + Real.pi ∈ Set.Icc Real.pi (2 * Real.pi) :=
        ⟨by linarith [hφ.1], by linarith⟩
      have hmρ : -ρ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      rw [hq3 (φ + Real.pi) hφ_pi (-ρ) hmρ, hq1 φ ⟨hφ.1, hφpi⟩ ρ hρ]
      have ha : φ + Real.pi - Real.pi = φ := by ring
      have hb : -(-ρ) = ρ := by ring
      rw [ha, hb]
    · have hφ_sub : φ - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hφ.2]⟩
      have hmρ : -ρ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      have hper1 : fTilde (φ + Real.pi) (-ρ) = fTilde (φ - Real.pi) (-ρ) := by
        have h1 := hper_φ (φ - Real.pi) (-ρ)
        have ha : φ - Real.pi + 2 * Real.pi = φ + Real.pi := by ring
        rw [ha] at h1
        exact h1
      rw [hper1, hq4 (φ - Real.pi) hφ_sub (-ρ) hmρ, hq2 φ ⟨hpiφ, hφ.2⟩ ρ hρ, neg_neg]
  have hglide_strip : ∀ φ : ℝ, ∀ ρ ∈ Set.Icc 0 1, fTilde (φ + Real.pi) (-ρ) = fTilde φ ρ := by
    intro φ ρ hρ
    obtain ⟨kφ, hkφ⟩ := modTwoPi_eq_sub_int φ
    have hφ_mem : modTwoPi φ ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨(modTwoPi_mem_Ico φ).1, (modTwoPi_mem_Ico φ).2.le⟩
    have h1 := hglide_fund (modTwoPi φ) hφ_mem ρ hρ
    have hs1 : fTilde (modTwoPi φ) ρ = fTilde φ ρ := by
      rw [hkφ]
      have ha : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha, periodic_int_phi fTilde hper_φ]
    have hs2 : fTilde (modTwoPi φ + Real.pi) (-ρ) = fTilde (φ + Real.pi) (-ρ) := by
      rw [hkφ]
      have ha : φ - (kφ : ℝ) * (2 * Real.pi) + Real.pi =
          (φ + Real.pi) + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [ha, periodic_int_phi fTilde hper_φ]
    rw [hs1, hs2] at h1
    exact h1
  let πD : C((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1), UnitDisk2) :=
    ⟨fun p ↦ ⟨polarPoint p.1.1 p.1.2,
        polarPoint_mem_unitDisk2 (abs_le.mpr ⟨by linarith [p.2.2.1], p.2.2.2⟩)⟩,
      (continuous_polarPoint.comp continuous_subtype_val).subtype_mk _⟩
  have hπD_quot : Topology.IsQuotientMap πD := isQuotientMap_polarToDisk_Icc
  let gIcc : C((Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1), E) :=
    ⟨fun p ↦ fTilde p.1.1 p.1.2, hf_cont.comp continuous_subtype_val⟩
  have hfactors_Icc : Function.FactorsThrough gIcc πD := by
    rintro ⟨⟨φ₁, ρ₁⟩, ⟨hφ₁, hρ₁⟩⟩ ⟨⟨φ₂, ρ₂⟩, ⟨hφ₂, hρ₂⟩⟩ hdisk
    dsimp only [ContinuousMap.coe_mk, πD, gIcc] at hdisk ⊢
    have hpt_eq : polarPoint φ₁ ρ₁ = polarPoint φ₂ ρ₂ := congrArg Subtype.val hdisk
    have hnorm : ‖polarPoint φ₁ ρ₁‖ = ‖polarPoint φ₂ ρ₂‖ := congrArg norm hpt_eq
    rw [norm_polarPoint, norm_polarPoint, abs_of_nonneg hρ₁.1, abs_of_nonneg hρ₂.1] at hnorm
    subst hnorm
    rcases eq_or_ne ρ₁ 0 with rfl | hρ_ne0
    · rw [hzero φ₁, hzero φ₂]
    · have hρ_pos : 0 < ρ₁ := lt_of_le_of_ne hρ₁.1 (Ne.symm hρ_ne0)
      have hcos_φ : Real.cos φ₁ = Real.cos φ₂ := by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpt_eq
        simp only [polarPoint_apply_zero] at h0
        exact mul_left_cancel₀ hρ_pos.ne' h0
      have hsin_φ : Real.sin φ₁ = Real.sin φ₂ := by
        have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hpt_eq
        simp only [polarPoint_apply_one] at h1
        exact mul_left_cancel₀ hρ_pos.ne' h1
      exact eq_of_cos_sin_eq_of_mem_Icc fTilde hper_φ hφ₁ hφ₂ hcos_φ hsin_φ
  let F : C(UnitDisk2, E) := hπD_quot.lift gIcc hfactors_Icc
  have hF_Icc : ∀ φ ρ : ℝ, ∀ hp : (φ, ρ) ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1,
      F ⟨polarPoint φ ρ,
          polarPoint_mem_unitDisk2 (abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩)⟩ =
        fTilde φ ρ := by
    intro φ ρ hp
    exact congrArg (fun fn ↦ fn ⟨(φ, ρ), hp⟩) (hπD_quot.lift_comp gIcc hfactors_Icc)
  refine ⟨F, fun φ ρ hρ ↦ ?_, fun G hG ↦ ?_⟩
  · obtain ⟨kφ, hkφ⟩ := modTwoPi_eq_sub_int φ
    have hφ_mem : modTwoPi φ ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨(modTwoPi_mem_Ico φ).1, (modTwoPi_mem_Ico φ).2.le⟩
    have hpt_shift : (⟨polarPoint (modTwoPi φ) ρ,
        polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ : UnitDisk2) =
        ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hkφ]
      have ha1 : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha1, periodic_int_phi polarPoint polarPoint_periodic_phi]
    have hf_shift : fTilde (modTwoPi φ) ρ = fTilde φ ρ := by
      rw [hkφ]
      have ha1 : φ - (kφ : ℝ) * (2 * Real.pi) = φ + ((-kφ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha1, periodic_int_phi fTilde hper_φ]
    rw [← hpt_shift, ← hf_shift]
    rcases le_total 0 ρ with hpos | hneg
    · exact hF_Icc (modTwoPi φ) ρ ⟨hφ_mem, ⟨hpos, hρ.2⟩⟩
    · have hmρ : -ρ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [hρ.1]⟩
      let φ₁ : ℝ := if modTwoPi φ ≤ Real.pi then modTwoPi φ + Real.pi else modTwoPi φ - Real.pi
      have hφ₁_mem : φ₁ ∈ Set.Icc 0 (2 * Real.pi) := by
        dsimp only [φ₁]
        split_ifs with hle
        · exact ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith⟩
        · exact ⟨by linarith, by linarith [hφ_mem.2, Real.pi_pos]⟩
      have hpt_eq : (⟨polarPoint φ₁ (-ρ),
          polarPoint_mem_unitDisk2 (abs_le.mpr ⟨by linarith [hmρ.1], hmρ.2⟩)⟩ : UnitDisk2) =
          ⟨polarPoint (modTwoPi φ) ρ, polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ := by
        apply Subtype.ext
        dsimp only [φ₁]
        split_ifs
        · exact polarPoint_glide (modTwoPi φ) ρ
        · exact polarPoint_glide_sub (modTwoPi φ) ρ
      have hf_eq : fTilde φ₁ (-ρ) = fTilde (modTwoPi φ) ρ := by
        dsimp only [φ₁]
        split_ifs
        · have hg := hglide_strip (modTwoPi φ) (-ρ) hmρ
          have ha : modTwoPi φ + Real.pi + Real.pi = modTwoPi φ + 2 * Real.pi := by ring
          have hg2 := hglide_strip (modTwoPi φ + Real.pi) (-ρ) hmρ
          rw [neg_neg, ha, hper_φ] at hg2
          exact hg2.symm
        · have hg := hglide_strip (modTwoPi φ - Real.pi) (-ρ) hmρ
          have ha : modTwoPi φ - Real.pi + Real.pi = modTwoPi φ := by ring
          rw [neg_neg, ha] at hg
          exact hg.symm
      rw [← hpt_eq, ← hf_eq]
      exact hF_Icc φ₁ (-ρ) ⟨hφ₁_mem, hmρ⟩
  · ext x
    obtain ⟨⟨φ, ρ⟩, hp, rfl⟩ := surjOn_polarToDisk_Icc (Set.mem_univ x)
    have hclamp : max (-1) (min 1 ρ) = ρ := by
      rw [min_eq_right hp.2.2, max_eq_right (by linarith [hp.2.1])]
    have hρ_mem : ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2.1], hp.2.2⟩
    have hG1 := hG φ hρ_mem
    have hF1 := hF_Icc φ ρ hp
    have hpt_eq : (⟨polarPoint φ (max (-1) (min 1 ρ)),
        polarPoint_mem_unitDisk2
          (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩ :
          UnitDisk2) =
        ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 (abs_le.mpr hρ_mem)⟩ :=
      Subtype.ext (by simp [hclamp])
    dsimp only
    rw [hpt_eq, hG1]
    exact hF1.symm

/-! ### 4. Intended-Domain Non-Vacuity and Separation Witnesses -/

/-- Smooth non-constant witness on `Sphere2`: $F(x, y, z) = (x + i y) + z \in \mathbb{C}$,
whose pullback is $e^{i\phi} \sin \theta + \cos \theta$ with both parity parts nonzero. -/
noncomputable def sampleSphereFun (p : Sphere2) : ℂ :=
  ((p : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
    Complex.I * ((p : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) +
    ((p : EuclideanSpace ℝ (Fin 3)) 2 : ℂ)

/-- `sampleSphereFun` satisfies all hypotheses of Lemma 1, is `BMC-I`, and
has both `dfsOddPart` and `dfsEvenPart` genuinely nonzero. -/
theorem sampleSphereFun_witness :
    let f := sphPullback sampleSphereFun
    (∀ φ θ : ℝ, f φ θ = dfsOddPart f φ θ + dfsEvenPart f φ θ) ∧
      (∀ φ θ : ℝ, dfsOddPart f φ (-θ) = -dfsOddPart f φ θ) ∧
      (∀ φ θ : ℝ, dfsOddPart f φ (θ + 2 * Real.pi) = dfsOddPart f φ θ) ∧
      (∀ φ θ : ℝ, dfsOddPart f (φ + Real.pi) θ = -dfsOddPart f φ θ) ∧
      (∀ φ θ : ℝ, dfsEvenPart f φ (-θ) = dfsEvenPart f φ θ) ∧
      (∀ φ θ : ℝ, dfsEvenPart f φ (θ + 2 * Real.pi) = dfsEvenPart f φ θ) ∧
      (∀ φ θ : ℝ, dfsEvenPart f (φ + Real.pi) θ = dfsEvenPart f φ θ) ∧
      (∀ φ : ℝ, dfsEvenPart f φ 0 = dfsEvenPart f 0 0) ∧
      (∀ φ : ℝ, dfsEvenPart f φ Real.pi = dfsEvenPart f 0 Real.pi) ∧
      dfsOddPart f 0 (Real.pi / 2) ≠ 0 ∧
      dfsEvenPart f 0 0 ≠ 0 ∧
      IsBMCI Real.pi Real.pi (dfsSphereExtend f) := by
  let f := sphPullback sampleSphereFun
  have hf_eq : ∀ φ θ : ℝ,
      f φ θ = (Real.cos φ * Real.sin θ : ℂ) +
        Complex.I * (Real.sin φ * Real.sin θ : ℂ) + (Real.cos θ : ℂ) := by
    intro φ θ
    simp [f, sphPullback_def, sampleSphereFun]
  have hodd_eval : ∀ φ θ : ℝ,
      dfsOddPart f φ θ = (Real.cos φ * Real.sin θ : ℂ) +
        Complex.I * (Real.sin φ * Real.sin θ : ℂ) := by
    intro φ θ
    rw [dfsOddPart_def, hf_eq, hf_eq, Real.cos_add_pi, Real.sin_add_pi, Complex.real_smul]
    push_cast
    ring
  have heven_eval : ∀ φ θ : ℝ, dfsEvenPart f φ θ = (Real.cos θ : ℂ) := by
    intro φ θ
    rw [dfsEvenPart_def, hf_eq, hf_eq, Real.cos_add_pi, Real.sin_add_pi, Complex.real_smul]
    push_cast
    ring
  refine ⟨fun φ θ ↦ (dfsOddPart_add_dfsEvenPart f φ θ).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ θ; rw [hodd_eval, hodd_eval, Real.sin_neg]; push_cast; ring
  · intro φ θ; rw [hodd_eval, hodd_eval, Real.sin_add_two_pi]
  · intro φ θ; rw [hodd_eval, hodd_eval, Real.cos_add_pi, Real.sin_add_pi]; push_cast; ring
  · intro φ θ; rw [heven_eval, heven_eval, Real.cos_neg]
  · intro φ θ; rw [heven_eval, heven_eval, Real.cos_add_two_pi]
  · intro φ θ; rw [heven_eval, heven_eval]
  · intro φ; rw [heven_eval, heven_eval]
  · intro φ; rw [heven_eval, heven_eval]
  · rw [hodd_eval]
    simp
  · rw [heven_eval]
    simp
  · exact isBMCI_dfsSphereExtend_complex f
      (fun φ θ ↦ (dfsOddPart_add_dfsEvenPart f φ θ).symm)
      (fun φ θ ↦ by rw [hodd_eval, hodd_eval, Real.sin_neg]; push_cast; ring)
      (fun φ θ ↦ by rw [hodd_eval, hodd_eval, Real.sin_add_two_pi])
      (fun φ θ ↦ by rw [hodd_eval, hodd_eval, Real.cos_add_pi, Real.sin_add_pi]; push_cast; ring)
      (fun φ θ ↦ by rw [heven_eval, heven_eval, Real.cos_neg])
      (fun φ θ ↦ by rw [heven_eval, heven_eval, Real.cos_add_two_pi])
      (fun φ θ ↦ by rw [heven_eval, heven_eval])
      (fun φ ↦ by rw [heven_eval, heven_eval])
      (fun φ ↦ by rw [heven_eval, heven_eval])

/-- Smooth non-constant witness on `UnitDisk2`: $F(x, y) = (x + i y) + (x^2 + y^2) \in \mathbb{C}$,
whose pullback is $\rho e^{i\phi} + \rho^2$ with both parity parts nonzero. -/
noncomputable def sampleDiskFun (p : UnitDisk2) : ℂ :=
  ((p : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) +
    Complex.I * ((p : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) +
    (((p : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 : ℝ) : ℂ)

/-- `sampleDiskFun` satisfies all hypotheses of Lemma 2, is `BMC-II`, and
has both `dfsOddPart` and `dfsEvenPart` genuinely nonzero. -/
theorem sampleDiskFun_witness :
    let f := diskPullback sampleDiskFun
    (∀ φ ρ : ℝ, f φ ρ = dfsOddPart f φ ρ + dfsEvenPart f φ ρ) ∧
      (∀ φ ρ : ℝ, dfsOddPart f φ (-ρ) = -dfsOddPart f φ ρ) ∧
      (∀ φ ρ : ℝ, dfsOddPart f (φ + Real.pi) ρ = -dfsOddPart f φ ρ) ∧
      (∀ φ ρ : ℝ, dfsEvenPart f φ (-ρ) = dfsEvenPart f φ ρ) ∧
      (∀ φ ρ : ℝ, dfsEvenPart f (φ + Real.pi) ρ = dfsEvenPart f φ ρ) ∧
      (∀ φ : ℝ, dfsEvenPart f φ 0 = dfsEvenPart f 0 0) ∧
      dfsOddPart f 0 1 ≠ 0 ∧
      dfsEvenPart f 0 1 ≠ 0 ∧
      IsBMCII Real.pi 1 (dfsDiskExtend f) := by
  let f := diskPullback sampleDiskFun
  have hf_eq : ∀ φ : ℝ, ∀ ρ : ℝ, |ρ| ≤ 1 →
      f φ ρ = (ρ * Real.cos φ : ℂ) + Complex.I * (ρ * Real.sin φ : ℂ) + (ρ ^ 2 : ℂ) := by
    intro φ ρ hρ
    rw [show f φ ρ = sampleDiskFun ⟨polarPoint φ ρ, polarPoint_mem_unitDisk2 hρ⟩ from
      diskPullback_of_abs_le sampleDiskFun φ ρ hρ]
    simp only [sampleDiskFun, polarPoint_apply_zero, polarPoint_apply_one]
    have hsq : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
      calc
        (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
            = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq]
    push_cast
    ring
  have hodd_eval : ∀ φ : ℝ, ∀ ρ : ℝ,
      dfsOddPart f φ ρ =
        (max (-1) (min 1 ρ) * Real.cos φ : ℂ) +
          Complex.I * (max (-1) (min 1 ρ) * Real.sin φ : ℂ) := by
    intro φ ρ
    have hclamp : |max (-1) (min 1 ρ)| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h1 : f φ ρ = f φ (max (-1) (min 1 ρ)) := by
      simp only [f, diskPullback_def]
      congr 2
      have hc : max (-1) (min 1 (max (-1) (min 1 ρ))) = max (-1) (min 1 ρ) := by
        have hle := abs_le.mp hclamp
        rw [min_eq_right hle.2, max_eq_right hle.1]
      rw [hc]
    have h2 : f (φ + Real.pi) ρ = f (φ + Real.pi) (max (-1) (min 1 ρ)) := by
      simp only [f, diskPullback_def]
      congr 2
      have hc : max (-1) (min 1 (max (-1) (min 1 ρ))) = max (-1) (min 1 ρ) := by
        have hle := abs_le.mp hclamp
        rw [min_eq_right hle.2, max_eq_right hle.1]
      rw [hc]
    rw [dfsOddPart_def, h1, h2, hf_eq φ _ hclamp, hf_eq (φ + Real.pi) _ hclamp,
      Real.cos_add_pi, Real.sin_add_pi, Complex.real_smul]
    push_cast
    ring
  have heven_eval : ∀ φ : ℝ, ∀ ρ : ℝ,
      dfsEvenPart f φ ρ = ((max (-1) (min 1 ρ)) ^ 2 : ℂ) := by
    intro φ ρ
    have hclamp : |max (-1) (min 1 ρ)| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h1 : f φ ρ = f φ (max (-1) (min 1 ρ)) := by
      simp only [f, diskPullback_def]
      congr 2
      have hc : max (-1) (min 1 (max (-1) (min 1 ρ))) = max (-1) (min 1 ρ) := by
        have hle := abs_le.mp hclamp
        rw [min_eq_right hle.2, max_eq_right hle.1]
      rw [hc]
    have h2 : f (φ + Real.pi) ρ = f (φ + Real.pi) (max (-1) (min 1 ρ)) := by
      simp only [f, diskPullback_def]
      congr 2
      have hc : max (-1) (min 1 (max (-1) (min 1 ρ))) = max (-1) (min 1 ρ) := by
        have hle := abs_le.mp hclamp
        rw [min_eq_right hle.2, max_eq_right hle.1]
      rw [hc]
    rw [dfsEvenPart_def, h1, h2, hf_eq φ _ hclamp, hf_eq (φ + Real.pi) _ hclamp,
      Real.cos_add_pi, Real.sin_add_pi, Complex.real_smul]
    push_cast
    ring
  have hclamp_neg : ∀ ρ : ℝ, max (-1) (min 1 (-ρ)) = -max (-1) (min 1 ρ) := by
    intro ρ
    rcases le_total ρ (-1) with hle1 | hge1
    · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_left hle1,
        max_eq_right (by norm_num)]
      norm_num
    · rcases le_total ρ 1 with hle2 | hge2
      · rw [min_eq_right hle2, min_eq_right (by linarith), max_eq_right hge1,
          max_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), min_eq_left hge2, max_eq_left (by linarith),
          max_eq_right (by norm_num)]
  refine ⟨fun φ ρ ↦ (dfsOddPart_add_dfsEvenPart f φ ρ).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ ρ; rw [hodd_eval, hodd_eval, hclamp_neg]; push_cast; ring
  · intro φ ρ; rw [hodd_eval, hodd_eval, Real.cos_add_pi, Real.sin_add_pi]; push_cast; ring
  · intro φ ρ; rw [heven_eval, heven_eval, hclamp_neg]; push_cast; ring
  · intro φ ρ; rw [heven_eval, heven_eval]
  · intro φ; rw [heven_eval, heven_eval]
  · rw [hodd_eval]
    simp
  · rw [heven_eval]
    simp
  · exact isBMCII_dfsDiskExtend_complex f
      (fun φ ρ ↦ (dfsOddPart_add_dfsEvenPart f φ ρ).symm)
      (fun φ ρ ↦ by rw [hodd_eval, hodd_eval, hclamp_neg]; push_cast; ring)
      (fun φ ρ ↦ by rw [hodd_eval, hodd_eval, Real.cos_add_pi, Real.sin_add_pi]; push_cast; ring)
      (fun φ ρ ↦ by rw [heven_eval, heven_eval, hclamp_neg]; push_cast; ring)
      (fun φ ρ ↦ by rw [heven_eval, heven_eval])
      (fun φ ↦ by rw [heven_eval, heven_eval])

/-- Separation witness for `IsBMC` vs `IsBMCI`: $f(\phi, \theta) = \cos(2\phi)$ satisfies the
parity/periodicity conditions of Lemma 1 (`IsBMC`), yet fails `IsBMCI` because it is non-constant
along $\theta = 0$. -/
theorem exists_isBMC_not_isBMCI :
    ∃ f : ℝ → ℝ → ℂ, IsBMC Real.pi Real.pi (dfsSphereExtend f) ∧
      ¬ IsBMCI Real.pi Real.pi (dfsSphereExtend f) := by
  let f : ℝ → ℝ → ℂ := fun φ _ ↦ (Real.cos (2 * φ) : ℂ)
  have hodd_zero : ∀ φ θ : ℝ, dfsOddPart f φ θ = 0 := by
    intro φ θ
    rw [dfsOddPart_def]
    have ha : 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi := by ring
    have hc : Real.cos (2 * (φ + Real.pi)) = Real.cos (2 * φ) := by
      rw [ha, Real.cos_add_two_pi]
    dsimp only [f]
    rw [hc, sub_self, smul_zero]
  have heven_per : ∀ φ θ : ℝ, dfsEvenPart f (φ + Real.pi) θ = dfsEvenPart f φ θ := by
    intro φ θ
    rw [dfsEvenPart_def, dfsEvenPart_def]
    have ha1 : 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi := by ring
    have ha2 : 2 * (φ + Real.pi + Real.pi) = 2 * (φ + Real.pi) + 2 * Real.pi := by ring
    have hc1 : Real.cos (2 * (φ + Real.pi)) = Real.cos (2 * φ) := by
      rw [ha1, Real.cos_add_two_pi]
    have hc2 : Real.cos (2 * (φ + Real.pi + Real.pi)) = Real.cos (2 * (φ + Real.pi)) := by
      rw [ha2, Real.cos_add_two_pi]
    dsimp only [f]
    rw [hc2, hc1, add_comm]
  refine ⟨f, ?_, ?_⟩
  · exact isBMC_dfsSphereExtend_complex f
      (fun φ θ ↦ (dfsOddPart_add_dfsEvenPart f φ θ).symm)
      (fun φ θ ↦ by simp [hodd_zero])
      (fun φ θ ↦ rfl)
      (fun φ θ ↦ by simp [hodd_zero])
      (fun φ θ ↦ rfl)
      (fun φ θ ↦ rfl)
      heven_per
  · intro hbmci
    rcases hbmci with ⟨_, _, hzero, _⟩
    have heq := hzero (Real.pi / 2)
    have hq1_a : dfsSphereExtend f (Real.pi / 2) 0 = (Real.cos (2 * (Real.pi / 2)) : ℂ) :=
      dfsSphereExtend_q1 f (by positivity) (by linarith [Real.pi_pos]) le_rfl Real.pi_pos
    have hq1_b : dfsSphereExtend f 0 0 = (Real.cos (2 * 0) : ℂ) :=
      dfsSphereExtend_q1 f le_rfl Real.pi_pos.le le_rfl Real.pi_pos
    rw [hq1_a, hq1_b] at heq
    have hc1 : Real.cos (2 * (Real.pi / 2)) = -1 := by
      have ha : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [ha, Real.cos_pi]
    have hc2 : Real.cos (2 * 0) = 1 := by simp
    rw [hc1, hc2] at heq
    norm_num at heq

/-- Separation witness for `IsBMC` vs `IsBMCII`: $f(\phi, \rho) = \cos(2\phi)$ satisfies the
parity/periodicity conditions of Lemma 2 (`IsBMC`), yet fails `IsBMCII` because it is non-constant
along $\rho = 0$. -/
theorem exists_isBMC_not_isBMCII :
    ∃ f : ℝ → ℝ → ℂ, IsBMC Real.pi 1 (dfsDiskExtend f) ∧
      ¬ IsBMCII Real.pi 1 (dfsDiskExtend f) := by
  let f : ℝ → ℝ → ℂ := fun φ _ ↦ (Real.cos (2 * φ) : ℂ)
  have hodd_zero : ∀ φ ρ : ℝ, dfsOddPart f φ ρ = 0 := by
    intro φ ρ
    rw [dfsOddPart_def]
    have ha : 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi := by ring
    have hc : Real.cos (2 * (φ + Real.pi)) = Real.cos (2 * φ) := by
      rw [ha, Real.cos_add_two_pi]
    dsimp only [f]
    rw [hc, sub_self, smul_zero]
  have heven_per : ∀ φ ρ : ℝ, dfsEvenPart f (φ + Real.pi) ρ = dfsEvenPart f φ ρ := by
    intro φ ρ
    rw [dfsEvenPart_def, dfsEvenPart_def]
    have ha1 : 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi := by ring
    have ha2 : 2 * (φ + Real.pi + Real.pi) = 2 * (φ + Real.pi) + 2 * Real.pi := by ring
    have hc1 : Real.cos (2 * (φ + Real.pi)) = Real.cos (2 * φ) := by
      rw [ha1, Real.cos_add_two_pi]
    have hc2 : Real.cos (2 * (φ + Real.pi + Real.pi)) = Real.cos (2 * (φ + Real.pi)) := by
      rw [ha2, Real.cos_add_two_pi]
    dsimp only [f]
    rw [hc2, hc1, add_comm]
  refine ⟨f, ?_, ?_⟩
  · exact isBMC_dfsDiskExtend_complex f
      (fun φ ρ ↦ (dfsOddPart_add_dfsEvenPart f φ ρ).symm)
      (fun φ ρ ↦ by simp [hodd_zero])
      (fun φ ρ ↦ by simp [hodd_zero])
      (fun φ ρ ↦ rfl)
      heven_per
  · intro hbmcii
    rcases hbmcii with ⟨_, hzero⟩
    have heq := hzero (Real.pi / 2)
    have hq1_a : dfsDiskExtend f (Real.pi / 2) 0 = (Real.cos (2 * (Real.pi / 2)) : ℂ) :=
      dfsDiskExtend_q1 f (by positivity) (by linarith [Real.pi_pos]) le_rfl
    have hq1_b : dfsDiskExtend f 0 0 = (Real.cos (2 * 0) : ℂ) :=
      dfsDiskExtend_q1 f le_rfl Real.pi_pos.le le_rfl
    rw [hq1_a, hq1_b] at heq
    have hc1 : Real.cos (2 * (Real.pi / 2)) = -1 := by
      have ha : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [ha, Real.cos_pi]
    have hc2 : Real.cos (2 * 0) = 1 := by simp
    rw [hc1, hc2] at heq
    norm_num at heq

end Papers.arxiv_2410_05439.DoubleFourierSphere
