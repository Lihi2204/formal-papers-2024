module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deven Mithal, Lorenzo Orecchia, "Geometry
   and Duality of Alternating Markov Chains", arXiv:2410.12721,
   https://arxiv.org/abs/2410.12721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12721.Bregman
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Denormalization, Log-Denormalization, Entropy Duality, and Affine Structure

This module formalizes Section 1.2 (definitions of $S_1, S_2$, Lemma 1.5, and Definition 1.6),
Section 2.2, and Section 2.3 of Deven Mithal and Lorenzo Orecchia,
*Geometry and Duality of Alternating Markov Chains* (`arXiv:2410.12721`):

* Full-support probability distributions $\mathcal{P}(\mathcal{T})$ (`OpenSimplex`), the positive
  orthant $\mathbb{R}_+^{\mathcal{T}}$ (`PosOrthant`), and the canonical restriction/extension
  bijection between distributions supported on $\mathcal{T} \subseteq \mathcal{X} \times
  \mathcal{Y}$ and vectors in `EuclideanSpace ℝ M.SupportType`.
* The matching-conditional sets $S_1, S_2 \subseteq \mathcal{P}(\mathcal{T})$, their intersection
  $\{\pi_{\mathrm{ES}}\} = S_1 \cap S_2$ (`paper.tex:234-238`), and **Lemma 1.5 (`lem-convexity`,
  `paper.tex:241-243`)**: convexity of $S_1$ and $S_2$.
* **Definition 1.6 (`def-denormalization`, `paper.tex:246-252`)**: Denormalization $\widetilde{S}$
  and logarithmic denormalization $\log \widetilde{S}$.
* **Section 2.2 (`paper.tex:359-403`)**: Scalar entropy $h(x) = x \log x - x$ (`scalarEntropy`,
  `scalarEntropyEReal`), vector entropy $H(\pi) = \sum_{\tau \in \mathcal{T}}
  (\pi(\tau) \log \pi(\tau) - \pi(\tau))$ (`entropyHEReal`), its Legendre status
  (`inGamma0_entropyHEReal`, `isLegendre_entropyHEReal`), **Proposition 2.6 (`prop-deform-KL`,
  `paper.tex:381-397`)**, and the simplex specialization $B_H(\pi, \rho) = D_{\mathrm{KL}}(\pi,
  \rho)$.
* **Section 2.3 (`paper.tex:404-447`)**: Fenchel dual $H^*(\ell) = \sum_{\tau \in \mathcal{T}}
  \exp \ell(\tau)$ (`dualEntropyEReal`, proved equal to the Fenchel conjugate of `entropyHEReal` in
  `fenchelConjugate_entropyHEReal`), the reverse-KL identity $D_{\mathrm{RKL}}(\pi, \rho) =
  B_{H^*}(\log \pi, \log \rho)$ derived via Lemma 2.3(3), and **Lemma 2.7
  (`lem-doubly-autoparallel`, `paper.tex:419-447`)**: $\log \widetilde{S}_1$ and
  $\log \widetilde{S}_2$ are affine subspaces of $\mathbb{R}^{\mathcal{T}}$ via the basis
  distributions $\{\mu_x\}_{x \in \mathcal{X}}$ and $\{\nu_y\}_{y \in \mathcal{Y}}$.
-/

public section

namespace Papers.arxiv_2410_12721

open Filter Set Finset ProbabilityTheory InformationTheory VariationalAnalysis
open PaperLib.Optimization
open TauCeti (fenchelConjugate subdifferential)
open scoped Topology InnerProductSpace

variable {T X Y : Type*}

/-! ### Positive Orthant $\mathbb{R}_+^{\mathcal{T}}$ and Open Simplex $\mathcal{P}(\mathcal{T})$ -/

/-- The positive orthant $\mathbb{R}_+^{\mathcal{T}} = \{u \in \mathbb{R}^{\mathcal{T}} \mid
\forall \tau, u(\tau) > 0\}$. -/
def PosOrthant (T : Type*) : Set (EuclideanSpace ℝ T) :=
  {u : EuclideanSpace ℝ T | ∀ τ : T, 0 < u τ}

@[simp]
lemma mem_posOrthant_iff {u : EuclideanSpace ℝ T} :
    u ∈ PosOrthant T ↔ ∀ τ : T, 0 < u τ := by rfl

theorem isOpen_posOrthant [Finite T] : IsOpen (PosOrthant T) := by
  have := Fintype.ofFinite T
  have heq : PosOrthant T = ⋂ τ : T, (fun u : EuclideanSpace ℝ T ↦ u τ) ⁻¹' Ioi (0 : ℝ) := by
    ext u
    simp [PosOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun τ ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) τ).continuous

theorem interior_posOrthant [Finite T] : interior (PosOrthant T) = PosOrthant T :=
  isOpen_posOrthant.interior_eq

theorem convex_posOrthant : Convex ℝ (PosOrthant T) := by
  intro u hu v hv a b ha hb hab τ
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu τ)) (mul_nonneg hb (hv τ).le)
  · rw [zero_add] at hab
    subst hab
    simp [hv τ]

theorem nonempty_posOrthant : (PosOrthant T).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : T ↦ (1 : ℝ)), fun _ ↦ zero_lt_one⟩

/-- Total mass $\pi(\mathcal{T}) = \sum_{\tau \in \mathcal{T}} \pi(\tau)$ of a vector on
$\mathcal{T}$. -/
def totalMass [Fintype T] (u : EuclideanSpace ℝ T) : ℝ :=
  ∑ τ : T, u τ

lemma totalMass_def [Fintype T] (u : EuclideanSpace ℝ T) :
    totalMass u = ∑ τ : T, u τ := by rfl

@[simp]
lemma totalMass_apply [Fintype T] (u : EuclideanSpace ℝ T) :
    totalMass u = ∑ τ : T, u τ := by rfl

theorem totalMass_pos_of_mem_posOrthant [Fintype T] [Nonempty T] {u : EuclideanSpace ℝ T}
    (hu : u ∈ PosOrthant T) :
    0 < totalMass u :=
  sum_pos (fun τ _ ↦ hu τ) univ_nonempty

/-- The open probability simplex $\mathcal{P}(\mathcal{T}) = \{p \in \mathbb{R}_+^{\mathcal{T}} \mid
\sum_{\tau \in \mathcal{T}} p(\tau) = 1\}$. -/
def OpenSimplex (T : Type*) [Fintype T] : Set (EuclideanSpace ℝ T) :=
  {p : EuclideanSpace ℝ T | (∀ τ : T, 0 < p τ) ∧ totalMass p = 1}

@[simp]
lemma mem_openSimplex_iff [Fintype T] {p : EuclideanSpace ℝ T} :
    p ∈ OpenSimplex T ↔ (∀ τ : T, 0 < p τ) ∧ totalMass p = 1 := by rfl

theorem openSimplex_subset_posOrthant [Fintype T] :
    OpenSimplex T ⊆ PosOrthant T :=
  fun _ hp ↦ hp.1

theorem pos_of_mem_openSimplex [Fintype T] {p : EuclideanSpace ℝ T} (hp : p ∈ OpenSimplex T)
    (τ : T) :
    0 < p τ :=
  hp.1 τ

theorem totalMass_of_mem_openSimplex [Fintype T] {p : EuclideanSpace ℝ T} (hp : p ∈ OpenSimplex T) :
    totalMass p = 1 :=
  hp.2

theorem isProbDist_of_mem_openSimplex [Fintype T] {p : EuclideanSpace ℝ T}
    (hp : p ∈ OpenSimplex T) :
    IsProbDist (⇑p) :=
  ⟨fun τ ↦ (hp.1 τ).le, hp.2⟩

theorem convex_openSimplex [Fintype T] : Convex ℝ (OpenSimplex T) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_posOrthant hp.1 hq.1 ha hb hab, ?_⟩
  have hp2 : ∑ τ : T, p τ = 1 := hp.2
  have hq2 : ∑ τ : T, q τ = 1 := hq.2
  simp only [totalMass_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, hp2, hq2, mul_one, hab]

theorem mem_openSimplex_smul_inv_totalMass [Fintype T] [Nonempty T] {u : EuclideanSpace ℝ T}
    (hu : u ∈ PosOrthant T) :
    (totalMass u)⁻¹ • u ∈ OpenSimplex T := by
  have hmass : 0 < totalMass u := totalMass_pos_of_mem_posOrthant hu
  refine ⟨fun τ ↦ mul_pos (inv_pos.mpr hmass) (hu τ), ?_⟩
  simp only [totalMass_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hmass.ne'

/-! ### Definition 1.6 (`def-denormalization`): Denormalization and Log-Denormalization -/

/-- The denormalization $\widetilde{S} = \{c \cdot p \mid c \in \mathbb{R}_+, p \in S\}$ of a
subset $S \subseteq \mathcal{P}(\mathcal{T})$. -/
def denormalize (S : Set (EuclideanSpace ℝ T)) : Set (EuclideanSpace ℝ T) :=
  {u : EuclideanSpace ℝ T | ∃ c : ℝ, 0 < c ∧ ∃ p ∈ S, u = c • p}

@[simp]
lemma mem_denormalize_iff {S : Set (EuclideanSpace ℝ T)} {u : EuclideanSpace ℝ T} :
    u ∈ denormalize S ↔ ∃ c : ℝ, 0 < c ∧ ∃ p ∈ S, u = c • p := by rfl

theorem self_subset_denormalize (S : Set (EuclideanSpace ℝ T)) : S ⊆ denormalize S :=
  fun p hp ↦ ⟨1, zero_lt_one, p, hp, (one_smul ℝ p).symm⟩

theorem denormalize_subset_posOrthant [Fintype T] {S : Set (EuclideanSpace ℝ T)}
    (hS : S ⊆ OpenSimplex T) :
    denormalize S ⊆ PosOrthant T := by
  rintro _ ⟨c, hc, p, hp, rfl⟩ τ
  exact mul_pos hc ((hS hp).1 τ)

theorem mem_denormalize_iff_of_subset_openSimplex [Fintype T] [Nonempty T]
    {S : Set (EuclideanSpace ℝ T)} (hS : S ⊆ OpenSimplex T) {u : EuclideanSpace ℝ T} :
    u ∈ denormalize S ↔ u ∈ PosOrthant T ∧ (totalMass u)⁻¹ • u ∈ S := by
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    have hp_simp := hS hp
    have hu_pos : c • p ∈ PosOrthant T := fun τ ↦ mul_pos hc (hp_simp.1 τ)
    have hp2 : ∑ τ : T, p τ = 1 := hp_simp.2
    have hmass : totalMass (c • p) = c := by
      simp only [totalMass_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sum, hp2, mul_one]
    refine ⟨hu_pos, ?_⟩
    rw [hmass, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hp
  · rintro ⟨hu_pos, hnorm⟩
    have hmass : 0 < totalMass u := totalMass_pos_of_mem_posOrthant hu_pos
    refine ⟨totalMass u, hmass, (totalMass u)⁻¹ • u, hnorm, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hmass.ne', one_smul]

theorem denormalize_openSimplex [Fintype T] [Nonempty T] :
    denormalize (OpenSimplex T) = PosOrthant T := by
  ext u
  rw [mem_denormalize_iff_of_subset_openSimplex Subset.rfl]
  exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, mem_openSimplex_smul_inv_totalMass hu⟩⟩

/-- Coordinate-wise logarithm $\log u \in \mathbb{R}^{\mathcal{T}}$. -/
noncomputable def logVec (u : EuclideanSpace ℝ T) : EuclideanSpace ℝ T :=
  WithLp.toLp 2 (fun τ ↦ Real.log (u τ))

lemma logVec_def (u : EuclideanSpace ℝ T) :
    logVec u = WithLp.toLp 2 (fun τ ↦ Real.log (u τ)) := by rfl

@[simp]
lemma logVec_apply (u : EuclideanSpace ℝ T) (τ : T) : logVec u τ = Real.log (u τ) := by rfl

/-- Coordinate-wise exponential $\exp \ell \in \mathbb{R}_+^{\mathcal{T}}$. -/
noncomputable def expVec (ℓ : EuclideanSpace ℝ T) : EuclideanSpace ℝ T :=
  WithLp.toLp 2 (fun τ ↦ Real.exp (ℓ τ))

lemma expVec_def (ℓ : EuclideanSpace ℝ T) :
    expVec ℓ = WithLp.toLp 2 (fun τ ↦ Real.exp (ℓ τ)) := by rfl

@[simp]
lemma expVec_apply (ℓ : EuclideanSpace ℝ T) (τ : T) : expVec ℓ τ = Real.exp (ℓ τ) := by rfl

theorem expVec_mem_posOrthant (ℓ : EuclideanSpace ℝ T) : expVec ℓ ∈ PosOrthant T :=
  fun τ ↦ Real.exp_pos (ℓ τ)

@[simp]
theorem logVec_expVec (ℓ : EuclideanSpace ℝ T) : logVec (expVec ℓ) = ℓ := by
  ext τ
  exact Real.log_exp (ℓ τ)

theorem expVec_logVec {u : EuclideanSpace ℝ T} (hu : u ∈ PosOrthant T) :
    expVec (logVec u) = u := by
  ext τ
  exact Real.exp_log (hu τ)

/-- The logarithmic denormalization $\log \widetilde{S} = \{\log u \mid u \in \widetilde{S}\}$ of
a subset $S \subseteq \mathcal{P}(\mathcal{T})$. -/
noncomputable def logDenormalize (S : Set (EuclideanSpace ℝ T)) : Set (EuclideanSpace ℝ T) :=
  logVec '' denormalize S

lemma logDenormalize_def (S : Set (EuclideanSpace ℝ T)) :
    logDenormalize S = logVec '' denormalize S := by rfl

@[simp]
lemma mem_logDenormalize_iff {S : Set (EuclideanSpace ℝ T)} {ℓ : EuclideanSpace ℝ T} :
    ℓ ∈ logDenormalize S ↔ ∃ u ∈ denormalize S, logVec u = ℓ := by rfl

theorem mem_logDenormalize_iff_expVec_mem [Fintype T] {S : Set (EuclideanSpace ℝ T)}
    (hS : S ⊆ OpenSimplex T) {ℓ : EuclideanSpace ℝ T} :
    ℓ ∈ logDenormalize S ↔ expVec ℓ ∈ denormalize S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [expVec_logVec (denormalize_subset_posOrthant hS hu)]
    exact hu
  · intro hexp
    exact ⟨expVec ℓ, hexp, logVec_expVec ℓ⟩

theorem logDenormalize_openSimplex [Fintype T] [Nonempty T] :
    logDenormalize (OpenSimplex T) = univ := by
  ext ℓ
  rw [mem_logDenormalize_iff_expVec_mem Subset.rfl, denormalize_openSimplex]
  exact ⟨fun _ ↦ trivial, fun _ ↦ expVec_mem_posOrthant ℓ⟩

/-! ### Section 2.2: Entropy, Bregman Divergence $B_H$, and Proposition 2.6 (`prop-deform-KL`) -/

/-- Scalar entropy function $h(x) = x \log x - x$. -/
noncomputable def scalarEntropy (x : ℝ) : ℝ :=
  x * Real.log x - x

lemma scalarEntropy_def (x : ℝ) : scalarEntropy x = x * Real.log x - x := by rfl

@[simp]
lemma scalarEntropy_apply (x : ℝ) : scalarEntropy x = x * Real.log x - x := by rfl

theorem hasDerivAt_scalarEntropy {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt scalarEntropy (Real.log x) x := by
  have h : scalarEntropy = fun y ↦ klFun y - 1 := by
    ext y
    simp only [scalarEntropy_apply, klFun_apply]
    ring
  rw [h]
  exact (hasDerivAt_klFun hx).sub_const 1

/-- Extended-real scalar entropy potential $h : \mathbb{R} \to \overline{\mathbb{R}}$, equal to
$x \log x - x$ on $[0, \infty)$ and $+\infty$ on $(-\infty, 0)$. -/
noncomputable def scalarEntropyEReal (x : ℝ) : EReal :=
  if 0 ≤ x then ((scalarEntropy x : ℝ) : EReal) else ⊤

theorem erealBregmanDiv_scalarEntropyEReal_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    erealBregmanDiv scalarEntropyEReal a b = a * Real.log (a / b) - a + b := by
  have hev : (fun x : ℝ ↦ (scalarEntropyEReal x).toReal) =ᶠ[𝓝 b] scalarEntropy := by
    filter_upwards [isOpen_Ioi.mem_nhds hb] with x hx
    simp only [scalarEntropyEReal, hx.le, ↓reduceIte, EReal.toReal_coe]
  have hderiv : HasDerivAt (fun x : ℝ ↦ (scalarEntropyEReal x).toReal) (Real.log b) b :=
    (hasDerivAt_scalarEntropy hb.ne').congr_of_eventuallyEq hev
  have hgrad : HasGradientAt (fun x : ℝ ↦ (scalarEntropyEReal x).toReal) (Real.log b) b := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hderiv.hasFDerivAt using 1
    ext
    simp only [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [erealBregmanDiv_eq_inner hgrad.differentiableAt a, hgrad.gradient,
    show (scalarEntropyEReal a).toReal = scalarEntropy a by
      simp only [scalarEntropyEReal, ha, ↓reduceIte, EReal.toReal_coe],
    show (scalarEntropyEReal b).toReal = scalarEntropy b by
      simp only [scalarEntropyEReal, hb.le, ↓reduceIte, EReal.toReal_coe],
    RCLike.inner_apply, conj_trivial, scalarEntropy_apply, scalarEntropy_apply]
  by_cases ha0 : a = 0
  · simp [ha0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rw [Real.log_div ha_pos.ne' hb.ne']
    ring

theorem erealBregmanDiv_scalarEntropyEReal_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ erealBregmanDiv scalarEntropyEReal a b := by
  rw [erealBregmanDiv_scalarEntropyEReal_eq ha hb]
  have hkl : a * Real.log (a / b) - a + b = b * klFun (a / b) := by
    rw [klFun_apply]
    have : b * (a / b * Real.log (a / b) + 1 - a / b) =
        (b * (a / b)) * Real.log (a / b) - b * (a / b) + b := by ring
    rw [this, mul_div_cancel₀ a hb.ne']
  rw [hkl]
  exact mul_nonneg hb.le (klFun_nonneg (div_nonneg ha hb.le))

theorem erealBregmanDiv_scalarEntropyEReal_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    erealBregmanDiv scalarEntropyEReal a b = 0 ↔ a = b := by
  rw [erealBregmanDiv_scalarEntropyEReal_eq ha hb]
  have hkl : a * Real.log (a / b) - a + b = b * klFun (a / b) := by
    rw [klFun_apply]
    have : b * (a / b * Real.log (a / b) + 1 - a / b) =
        (b * (a / b)) * Real.log (a / b) - b * (a / b) + b := by ring
    rw [this, mul_div_cancel₀ a hb.ne']
  rw [hkl, mul_eq_zero, or_iff_right hb.ne', klFun_eq_zero_iff (div_nonneg ha hb.le),
    div_eq_one_iff_eq hb.ne']

/-- Extended-real vector entropy potential
$H(\pi) := \sum_{\tau \in \mathcal{T}} (\pi(\tau) \log \pi(\tau) - \pi(\tau))$ on the nonnegative
orthant of `EuclideanSpace ℝ T`, extended by $+\infty$ outside. -/
noncomputable def entropyHEReal [Fintype T] (π : EuclideanSpace ℝ T) : EReal :=
  by
    classical
    exact if ∀ τ : T, 0 ≤ π τ then ((∑ τ : T, scalarEntropy (π τ) : ℝ) : EReal) else ⊤

theorem entropyHEReal_apply_of_nonneg [Fintype T] {π : EuclideanSpace ℝ T}
    (hπ : ∀ τ : T, 0 ≤ π τ) :
    entropyHEReal π = ((∑ τ : T, scalarEntropy (π τ) : ℝ) : EReal) := by
  classical
  simp [entropyHEReal, hπ]

theorem entropyHEReal_apply_of_not_nonneg [Fintype T] {π : EuclideanSpace ℝ T}
    (hπ : ¬ ∀ τ : T, 0 ≤ π τ) :
    entropyHEReal π = ⊤ := by
  classical
  simp [entropyHEReal, hπ]

theorem entropyHEReal_ne_top_iff [Fintype T] (π : EuclideanSpace ℝ T) :
    entropyHEReal π ≠ ⊤ ↔ ∀ τ : T, 0 ≤ π τ := by
  by_cases h : ∀ τ : T, 0 ≤ π τ
  · rw [entropyHEReal_apply_of_nonneg h]
    exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [entropyHEReal_apply_of_not_nonneg h]
    exact ⟨fun ht ↦ absurd rfl ht, fun h' ↦ absurd h' h⟩

theorem effDom_entropyHEReal [Fintype T] :
    {π : EuclideanSpace ℝ T | entropyHEReal π ≠ ⊤} =
      {π : EuclideanSpace ℝ T | ∀ τ : T, 0 ≤ π τ} := by
  ext π
  exact entropyHEReal_ne_top_iff π

theorem interior_effDom_entropyHEReal [Fintype T] :
    interior {π : EuclideanSpace ℝ T | entropyHEReal π ≠ ⊤} = PosOrthant T := by
  rw [effDom_entropyHEReal]
  apply subset_antisymm
  · intro u hu τ
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    by_contra hle
    push Not at hle
    have hu_nn : 0 ≤ u τ := interior_subset hu τ
    have hu0 : u τ = 0 := le_antisymm hle hu_nn
    classical
    let w : EuclideanSpace ℝ T :=
      WithLp.toLp 2 (fun σ : T ↦ if σ = τ then -(r / 2) else u σ)
    have hw_dist : dist w u < r := by
      rw [PiLp.dist_eq_of_L2]
      have hsq : ∑ σ : T, dist (w σ) (u σ) ^ 2 = (r / 2) ^ 2 := by
        rw [Finset.sum_eq_single τ]
        · simp [w, hu0, abs_of_pos hr_pos]
        · intro σ _ hne
          simp [w, hne]
        · intro h
          exact absurd (Finset.mem_univ τ) h
      rw [hsq, Real.sqrt_sq (half_pos hr_pos).le]
      linarith
    have hw_nn : 0 ≤ w τ := interior_subset (hball hw_dist) τ
    simp only [w, ↓reduceIte] at hw_nn
    linarith
  · exact interior_maximal (fun u hu τ ↦ (hu τ).le) isOpen_posOrthant

private lemma continuous_finset_sum_helper {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x : α ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

theorem inGamma0_entropyHEReal [Fintype T] :
    InGamma0 (entropyHEReal (T := T)) := by
  rw [inGamma0_iff]
  refine ⟨⟨fun π ↦ ?_, ⟨0, ?_⟩⟩, ?_, ?_⟩
  · by_cases h : ∀ τ : T, 0 ≤ π τ
    · rw [entropyHEReal_apply_of_nonneg h]
      exact EReal.coe_ne_bot _
    · rw [entropyHEReal_apply_of_not_nonneg h]
      exact top_ne_bot
  · simp [entropyHEReal_ne_top_iff]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top =>
      have huniv : entropyHEReal (T := T) ⁻¹' Iic ⊤ = Set.univ := by
        ext π; simp
      rw [huniv]
      exact isClosed_univ
    | bot =>
      have hemp : entropyHEReal (T := T) ⁻¹' Iic ⊥ = ∅ := by
        ext π
        simp only [Set.mem_preimage, Set.mem_Iic, mem_empty_iff_false, iff_false, not_le]
        by_cases h : ∀ τ : T, 0 ≤ π τ
        · rw [entropyHEReal_apply_of_nonneg h]
          exact EReal.bot_lt_coe _
        · rw [entropyHEReal_apply_of_not_nonneg h]
          exact bot_lt_top
      rw [hemp]
      exact isClosed_empty
    | coe r =>
      have hset : entropyHEReal (T := T) ⁻¹' Iic (r : EReal) =
          {π : EuclideanSpace ℝ T | ∀ τ : T, 0 ≤ π τ} ∩
            {π : EuclideanSpace ℝ T | ∑ τ : T, scalarEntropy (π τ) ≤ r} := by
        ext π
        simp only [Set.mem_preimage, Set.mem_Iic, mem_inter_iff, mem_ofPred_eq]
        by_cases h : ∀ τ : T, 0 ≤ π τ
        · rw [entropyHEReal_apply_of_nonneg h, EReal.coe_le_coe_iff]
          exact ⟨fun hr ↦ ⟨h, hr⟩, fun hr ↦ hr.2⟩
        · rw [entropyHEReal_apply_of_not_nonneg h]
          exact ⟨fun hr ↦ absurd (top_le_iff.mp hr) (EReal.coe_ne_top r), fun hr ↦ absurd hr.1 h⟩
      rw [hset]
      have hclosed1 : IsClosed {π : EuclideanSpace ℝ T | ∀ τ : T, 0 ≤ π τ} := by
        have heq : {π : EuclideanSpace ℝ T | ∀ τ : T, 0 ≤ π τ} =
            ⋂ τ : T, (fun π : EuclideanSpace ℝ T ↦ π τ) ⁻¹' Ici (0 : ℝ) := by
          ext π; simp
        rw [heq]
        exact isClosed_iInter fun τ ↦
          isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) τ).continuous
      have hcont : Continuous (fun π : EuclideanSpace ℝ T ↦ ∑ τ : T, scalarEntropy (π τ)) := by
        unfold scalarEntropy
        exact continuous_finset_sum_helper univ fun τ _ ↦
          (Real.continuous_mul_log.sub continuous_id).comp
            (EuclideanSpace.proj (𝕜 := ℝ) τ).continuous
      exact hclosed1.inter (isClosed_Iic.preimage hcont)
  · intro ⟨π₁, r₁⟩ h₁ ⟨π₂, r₂⟩ h₂ a b ha hb hab
    have h₁' : (∀ τ, 0 ≤ π₁ τ) ∧ ∑ τ : T, scalarEntropy (π₁ τ) ≤ r₁ := by
      by_cases h : ∀ τ, 0 ≤ π₁ τ
      · rw [mem_ofPred_eq, entropyHEReal_apply_of_nonneg h, EReal.coe_le_coe_iff] at h₁
        exact ⟨h, h₁⟩
      · rw [mem_ofPred_eq, entropyHEReal_apply_of_not_nonneg h, top_le_iff] at h₁
        exact absurd h₁ (EReal.coe_ne_top r₁)
    have h₂' : (∀ τ, 0 ≤ π₂ τ) ∧ ∑ τ : T, scalarEntropy (π₂ τ) ≤ r₂ := by
      by_cases h : ∀ τ, 0 ≤ π₂ τ
      · rw [mem_ofPred_eq, entropyHEReal_apply_of_nonneg h, EReal.coe_le_coe_iff] at h₂
        exact ⟨h, h₂⟩
      · rw [mem_ofPred_eq, entropyHEReal_apply_of_not_nonneg h, top_le_iff] at h₂
        exact absurd h₂ (EReal.coe_ne_top r₂)
    have hnn : ∀ τ : T, 0 ≤ (a • π₁ + b • π₂) τ := fun τ ↦
      add_nonneg (mul_nonneg ha (h₁'.1 τ)) (mul_nonneg hb (h₂'.1 τ))
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, entropyHEReal_apply_of_nonneg hnn, EReal.coe_le_coe_iff]
    have hconv_term : ∀ τ : T, scalarEntropy ((a • π₁ + b • π₂) τ) ≤
        a * scalarEntropy (π₁ τ) + b * scalarEntropy (π₂ τ) := fun τ ↦ by
      have hml := Real.convexOn_mul_log.2 (h₁'.1 τ) (h₂'.1 τ) ha hb hab
      simp only [scalarEntropy_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hml ⊢
      linarith
    calc ∑ τ : T, scalarEntropy ((a • π₁ + b • π₂) τ)
        ≤ ∑ τ : T, (a * scalarEntropy (π₁ τ) + b * scalarEntropy (π₂ τ)) :=
          sum_le_sum fun τ _ ↦ hconv_term τ
      _ = a * (∑ τ : T, scalarEntropy (π₁ τ)) + b * (∑ τ : T, scalarEntropy (π₂ τ)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ a * r₁ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h₁'.2 ha) (mul_le_mul_of_nonneg_left h₂'.2 hb)

/-- The gradient of the entropy potential $H$ on $\mathbb{R}_+^{\mathcal{T}}$ is the
coordinate-wise logarithm $\nabla H(\rho) = \log \rho$. -/
theorem gradient_entropyHEReal [Fintype T] {ρ : EuclideanSpace ℝ T} (hρ : ρ ∈ PosOrthant T) :
    gradient (fun z : EuclideanSpace ℝ T ↦ (entropyHEReal z).toReal) ρ = logVec ρ := by
  have hgrad_raw : HasGradientAt (fun z : EuclideanSpace ℝ T ↦ ∑ τ : T, scalarEntropy (z τ))
      (logVec ρ) ρ :=
    hasGradientAt_separable_euclidean fun τ ↦ hasDerivAt_scalarEntropy (hρ τ).ne'
  have hev : (fun z : EuclideanSpace ℝ T ↦ (entropyHEReal z).toReal) =ᶠ[𝓝 ρ]
      fun z : EuclideanSpace ℝ T ↦ ∑ τ : T, scalarEntropy (z τ) := by
    filter_upwards [isOpen_posOrthant.mem_nhds hρ] with z hz
    rw [entropyHEReal_apply_of_nonneg (fun τ ↦ (hz τ).le), EReal.toReal_coe]
  exact (hgrad_raw.congr_of_eventuallyEq hev).gradient

/-- Explicit coordinate formula for $B_H(\pi, \rho)$ on $\mathbb{R}_+^{\mathcal{T}}$:
$B_H(\pi, \rho) = \sum_{\tau \in \mathcal{T}} \left(\pi(\tau) \log \frac{\pi(\tau)}{\rho(\tau)}
- \pi(\tau) + \rho(\tau)\right)$. -/
theorem erealBregmanDiv_entropyHEReal_eq [Fintype T] {π ρ : EuclideanSpace ℝ T}
    (hπ : π ∈ PosOrthant T) (hρ : ρ ∈ PosOrthant T) :
    erealBregmanDiv entropyHEReal π ρ =
      ∑ τ : T, (π τ * Real.log (π τ / ρ τ) - π τ + ρ τ) := by
  have hgrad_raw : HasGradientAt (fun z : EuclideanSpace ℝ T ↦ ∑ τ : T, scalarEntropy (z τ))
      (logVec ρ) ρ :=
    hasGradientAt_separable_euclidean fun τ ↦ hasDerivAt_scalarEntropy (hρ τ).ne'
  have hev : (fun z : EuclideanSpace ℝ T ↦ (entropyHEReal z).toReal) =ᶠ[𝓝 ρ]
      fun z : EuclideanSpace ℝ T ↦ ∑ τ : T, scalarEntropy (z τ) := by
    filter_upwards [isOpen_posOrthant.mem_nhds hρ] with z hz
    rw [entropyHEReal_apply_of_nonneg (fun τ ↦ (hz τ).le), EReal.toReal_coe]
  have hgrad := hgrad_raw.congr_of_eventuallyEq hev
  rw [erealBregmanDiv_eq_inner hgrad.differentiableAt π, hgrad.gradient,
    entropyHEReal_apply_of_nonneg (fun τ ↦ (hπ τ).le),
    entropyHEReal_apply_of_nonneg (fun τ ↦ (hρ τ).le),
    EReal.toReal_coe, EReal.toReal_coe, PiLp.inner_apply, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [scalarEntropy_apply, RCLike.inner_apply, conj_trivial, logVec_apply, PiLp.sub_apply]
  rw [Real.log_div (hπ τ).ne' (hρ τ).ne']
  ring

/-- Decomposition of the positive-orthant entropy Bregman divergence into the scalar entropy
Bregman divergence of total masses plus the mass-weighted discrete KL divergence:
$$B_H(\pi, \rho) = B_h(\pi(\mathcal{T}), \rho(\mathcal{T})) +
\pi(\mathcal{T}) \cdot D_{\mathrm{KL}}\left(\frac{\pi}{\pi(\mathcal{T})},
\frac{\rho}{\rho(\mathcal{T})}\right).$$ -/
theorem erealBregmanDiv_entropyHEReal_eq_scalar_add_discreteKLDiv [Fintype T] [Nonempty T]
    {π ρ : EuclideanSpace ℝ T} (hπ : π ∈ PosOrthant T) (hρ : ρ ∈ PosOrthant T) :
    erealBregmanDiv entropyHEReal π ρ =
      erealBregmanDiv scalarEntropyEReal (totalMass π) (totalMass ρ) +
        totalMass π * discreteKLDiv (⇑((totalMass π)⁻¹ • π)) (⇑((totalMass ρ)⁻¹ • ρ)) := by
  have hmπ : 0 < totalMass π := totalMass_pos_of_mem_posOrthant hπ
  have hmρ : 0 < totalMass ρ := totalMass_pos_of_mem_posOrthant hρ
  rw [erealBregmanDiv_entropyHEReal_eq hπ hρ,
    erealBregmanDiv_scalarEntropyEReal_eq hmπ.le hmρ, discreteKLDiv_eq_sum, mul_sum]
  have hlog : ∀ τ : T,
      totalMass π *
          (((totalMass π)⁻¹ • π) τ *
            Real.log (((totalMass π)⁻¹ • π) τ / ((totalMass ρ)⁻¹ • ρ) τ)) =
        π τ * Real.log (π τ / ρ τ) - π τ * Real.log (totalMass π / totalMass ρ) := fun τ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hmul : totalMass π * ((totalMass π)⁻¹ * π τ) = π τ :=
      mul_inv_cancel_left₀ hmπ.ne' (π τ)
    have hquot : ((totalMass π)⁻¹ * π τ) / ((totalMass ρ)⁻¹ * ρ τ) =
        (π τ / ρ τ) / (totalMass π / totalMass ρ) := by
      field_simp [hmπ.ne', hmρ.ne', (hρ τ).ne']
    rw [← mul_assoc, hmul, hquot,
      Real.log_div (div_pos (hπ τ) (hρ τ)).ne' (div_pos hmπ hmρ).ne', mul_sub]
  simp_rw [hlog, sum_sub_distrib, sum_add_distrib, ← sum_mul, totalMass_apply]
  rw [sum_sub_distrib]
  ring

/-- On the open probability simplex $\mathcal{P}(\mathcal{T})$, the entropy Bregman divergence
coincides with the discrete KL divergence: $B_H(\pi, \rho) = D_{\mathrm{KL}}(\pi, \rho)$. -/
theorem erealBregmanDiv_entropyHEReal_eq_discreteKLDiv_of_mem_openSimplex [Fintype T] [Nonempty T]
    {π ρ : EuclideanSpace ℝ T} (hπ : π ∈ OpenSimplex T) (hρ : ρ ∈ OpenSimplex T) :
    erealBregmanDiv entropyHEReal π ρ = discreteKLDiv (⇑π) (⇑ρ) := by
  rw [erealBregmanDiv_entropyHEReal_eq_scalar_add_discreteKLDiv hπ.1 hρ.1, hπ.2, hρ.2,
    erealBregmanDiv_self, inv_one, one_smul, one_smul, one_mul, zero_add]

/-! ### Section 2.3: Fenchel Duality, Dual Entropy $H^*$, and Reverse KL Identity -/

/-- Dual entropy potential $H^*(\ell) := \sum_{\tau \in \mathcal{T}} \exp \ell(\tau)$ on
`EuclideanSpace ℝ T`. -/
noncomputable def dualEntropy [Fintype T] (ℓ : EuclideanSpace ℝ T) : ℝ :=
  ∑ τ : T, Real.exp (ℓ τ)

lemma dualEntropy_def [Fintype T] (ℓ : EuclideanSpace ℝ T) :
    dualEntropy ℓ = ∑ τ : T, Real.exp (ℓ τ) := by rfl

/-- Extended-real dual entropy potential $H^* : \mathbb{R}^{\mathcal{T}} \to
\overline{\mathbb{R}}$. -/
noncomputable def dualEntropyEReal [Fintype T] (ℓ : EuclideanSpace ℝ T) : EReal :=
  (dualEntropy ℓ : EReal)

lemma dualEntropyEReal_def [Fintype T] (ℓ : EuclideanSpace ℝ T) :
    dualEntropyEReal ℓ = (dualEntropy ℓ : EReal) := by rfl

@[simp]
lemma effDom_dualEntropyEReal [Fintype T] :
    {ℓ : EuclideanSpace ℝ T | dualEntropyEReal ℓ ≠ ⊤} = univ := by
  ext ℓ
  simp [dualEntropyEReal]

lemma interior_effDom_dualEntropyEReal [Fintype T] :
    interior {ℓ : EuclideanSpace ℝ T | dualEntropyEReal ℓ ≠ ⊤} = univ := by
  rw [effDom_dualEntropyEReal, interior_univ]

theorem hasGradientAt_dualEntropy [Fintype T] (ℓ : EuclideanSpace ℝ T) :
    HasGradientAt dualEntropy (expVec ℓ) ℓ :=
  hasGradientAt_separable_euclidean fun τ ↦ Real.hasDerivAt_exp (ℓ τ)

/-- The gradient of the dual entropy $H^*$ is the coordinate-wise exponential
$\nabla H^*(\ell) = \exp \ell$. -/
theorem gradient_dualEntropyEReal [Fintype T] (ℓ : EuclideanSpace ℝ T) :
    gradient (fun z : EuclideanSpace ℝ T ↦ (dualEntropyEReal z).toReal) ℓ = expVec ℓ := by
  have heq : (fun z : EuclideanSpace ℝ T ↦ (dualEntropyEReal z).toReal) = dualEntropy := by
    ext z
    simp [dualEntropyEReal]
  rw [heq]
  exact (hasGradientAt_dualEntropy ℓ).gradient

theorem inGamma0_dualEntropyEReal [Fintype T] :
    InGamma0 (dualEntropyEReal (T := T)) := by
  rw [inGamma0_iff]
  refine ⟨⟨fun ℓ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · have hcont : Continuous (dualEntropy (T := T)) :=
      continuous_finset_sum_helper univ fun τ _ ↦
        Real.continuous_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) τ).continuous
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · intro ⟨ℓ₁, r₁⟩ h₁ ⟨ℓ₂, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, dualEntropyEReal, EReal.coe_le_coe_iff] at h₁ h₂
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, dualEntropyEReal, EReal.coe_le_coe_iff]
    have hconv_term : ∀ τ : T, Real.exp ((a • ℓ₁ + b • ℓ₂) τ) ≤
        a * Real.exp (ℓ₁ τ) + b * Real.exp (ℓ₂ τ) := fun τ ↦ by
      have hexp := strictConvexOn_exp.convexOn.2 (mem_univ (ℓ₁ τ)) (mem_univ (ℓ₂ τ)) ha hb hab
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hexp
    calc dualEntropy (a • ℓ₁ + b • ℓ₂)
        ≤ ∑ τ : T, (a * Real.exp (ℓ₁ τ) + b * Real.exp (ℓ₂ τ)) :=
          sum_le_sum fun τ _ ↦ hconv_term τ
      _ = a * dualEntropy ℓ₁ + b * dualEntropy ℓ₂ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, dualEntropy_def, dualEntropy_def]
      _ ≤ a * r₁ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

theorem subdifferential_dualEntropyEReal [Fintype T] (ℓ : EuclideanSpace ℝ T) :
    subdifferential (innerₗ (EuclideanSpace ℝ T)) dualEntropyEReal ℓ = {expVec ℓ} := by
  ext g
  rw [mem_singleton_iff, TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ T)) (f := dualEntropyEReal)
    (fun x' ↦ EReal.coe_ne_bot (dualEntropy x')) (EReal.coe_ne_top (dualEntropy ℓ))]
  constructor
  · intro hg
    let L : EuclideanSpace ℝ T →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ T) g
    have hmin : IsLocalMin (fun x' ↦ dualEntropy x' - L x') ℓ := by
      refine Filter.Eventually.of_forall fun x' ↦ ?_
      have hle := hg x' (EReal.coe_ne_top _)
      simp only [dualEntropyEReal, EReal.toReal_coe, innerₗ_apply_apply] at hle
      rw [real_inner_comm g (x' - ℓ), inner_sub_right] at hle
      have hL1 : L x' = ⟪g, x'⟫_ℝ := InnerProductSpace.toDual_apply_apply
      have hL2 : L ℓ = ⟪g, ℓ⟫_ℝ := InnerProductSpace.toDual_apply_apply
      dsimp only
      linarith
    have hf : HasFDerivAt (fun x' ↦ dualEntropy x' - L x')
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ T) (expVec ℓ) - L) ℓ :=
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_dualEntropy ℓ)).sub L.hasFDerivAt
    have hzero : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ T) (expVec ℓ) - L = 0 :=
      hmin.hasFDerivAt_eq_zero hf
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ T)).injective (sub_eq_zero.mp hzero)).symm
  · rintro rfl ℓ' _
    simp only [dualEntropyEReal, EReal.toReal_coe, innerₗ_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, expVec_apply, PiLp.sub_apply, dualEntropy_def,
      ← sum_add_distrib]
    refine sum_le_sum fun τ _ ↦ ?_
    have h1 := Real.add_one_le_exp (ℓ' τ - ℓ τ)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ τ)).le
    have hexp : Real.exp (ℓ τ) * Real.exp (ℓ' τ - ℓ τ) = Real.exp (ℓ' τ) := by
      rw [← Real.exp_add, add_sub_cancel]
    linarith

/-- The dual entropy potential $H^*(\ell) = \sum_{\tau \in \mathcal{T}} \exp \ell(\tau)$ is a
Legendre function on `EuclideanSpace ℝ T`. -/
theorem isLegendre_dualEntropyEReal [Fintype T] :
    IsLegendre (dualEntropyEReal (T := T)) := by
  rw [isLegendre_iff]
  refine ⟨?_, ?_⟩
  · rw [inGamma0_dualEntropyEReal.isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential,
      MonotoneOperator.isAtMostSingleValued_iff]
    intro ℓ
    rw [subdifferential_dualEntropyEReal]
    exact subsingleton_singleton
  · have hiff :=
      inGamma0_dualEntropyEReal (T := T)
        |>.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential
    rw [hiff, MonotoneOperator.isSetStrictlyMonotone_iff]
    intro ℓ₁ ℓ₂ u v hu hv hne
    rw [subdifferential_dualEntropyEReal, mem_singleton_iff] at hu hv
    subst hu hv
    rw [PiLp.inner_apply]
    have hnn : ∀ τ ∈ (univ : Finset T),
        0 ≤ ⟪(ℓ₁ - ℓ₂) τ, (expVec ℓ₁ - expVec ℓ₂) τ⟫_ℝ := fun τ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, expVec_apply]
      rcases le_total (ℓ₁ τ) (ℓ₂ τ) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)) (sub_nonpos.mpr hle)
      · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)) (sub_nonneg.mpr hle)
    have hex : ∃ τ : T, ℓ₁ τ ≠ ℓ₂ τ := by
      by_contra! hall
      exact hne (by ext τ; exact hall τ)
    obtain ⟨τ₀, hτ₀⟩ := hex
    refine sum_pos' hnn ⟨τ₀, Finset.mem_univ τ₀, ?_⟩
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, expVec_apply]
    rcases lt_or_gt_of_ne hτ₀ with hlt | hlt
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (Real.exp_lt_exp.mpr hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)) (sub_pos.mpr hlt)

/-- The Fenchel conjugate of the entropy potential $H$ on `EuclideanSpace ℝ T` is the dual entropy
potential $H^*(\ell) = \sum_{\tau \in \mathcal{T}} \exp \ell(\tau)$. -/
theorem fenchelConjugate_entropyHEReal [Fintype T] :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ T)) (entropyHEReal (T := T)) =
      dualEntropyEReal := by
  funext ℓ
  rw [TauCeti.fenchelConjugate_apply, dualEntropyEReal_def]
  apply le_antisymm
  · refine iSup_le fun π ↦ ?_
    by_cases hπ : ∀ τ : T, 0 ≤ π τ
    · rw [entropyHEReal_apply_of_nonneg hπ, innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, PiLp.inner_apply, dualEntropy_def, ← sum_sub_distrib]
      refine sum_le_sum fun τ _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, scalarEntropy_apply]
      by_cases h0 : π τ = 0
      · simp [h0, (Real.exp_pos (ℓ τ)).le]
      · have hpos : 0 < π τ := lt_of_le_of_ne (hπ τ) (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (ℓ τ)) hpos)
        rw [Real.log_div (Real.exp_pos (ℓ τ)).ne' hpos.ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hcancel : π τ * (Real.exp (ℓ τ) / π τ - 1) = Real.exp (ℓ τ) - π τ := by
          field_simp [hpos.ne']
        linarith
    · rw [entropyHEReal_apply_of_not_nonneg hπ, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  · refine le_iSup_of_le (expVec ℓ) ?_
    rw [entropyHEReal_apply_of_nonneg (fun τ ↦ (expVec_mem_posOrthant ℓ τ).le),
      innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, PiLp.inner_apply,
      dualEntropy_def, ← sum_sub_distrib]
    refine le_of_eq (sum_congr rfl fun τ _ ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, expVec_apply, scalarEntropy_apply, Real.log_exp]
    ring

/-- The entropy potential $H$ on `EuclideanSpace ℝ T` is a Legendre function, deduced by Fenchel
conjugate duality from `isLegendre_dualEntropyEReal`. -/
theorem isLegendre_entropyHEReal [Fintype T] :
    IsLegendre (entropyHEReal (T := T)) := by
  have hconj : IsLegendre (fenchelConjugate (innerₗ (EuclideanSpace ℝ T))
      (entropyHEReal (T := T))) := by
    rw [fenchelConjugate_entropyHEReal]
    exact isLegendre_dualEntropyEReal
  exact (inGamma0_entropyHEReal (T := T)).isLegendre_fenchelConjugate_iff.mp hconj

/-- Dual Bregman divergence identity on `EuclideanSpace ℝ T`, derived by Legendre duality:
$B_{H^*}(\ell, \ell') = B_H(\exp \ell', \exp \ell)$. -/
theorem erealBregmanDiv_dualEntropyEReal_eq_entropyHEReal [Fintype T]
    (ℓ ℓ' : EuclideanSpace ℝ T) :
    erealBregmanDiv dualEntropyEReal ℓ ℓ' =
      erealBregmanDiv entropyHEReal (expVec ℓ') (expVec ℓ) := by
  have hdual := erealBregmanDiv_eq_fenchelConjugate inGamma0_entropyHEReal isLegendre_entropyHEReal
    (p := expVec ℓ') (q := expVec ℓ)
    (by rw [interior_effDom_entropyHEReal]; exact expVec_mem_posOrthant ℓ')
    (by rw [interior_effDom_entropyHEReal]; exact expVec_mem_posOrthant ℓ)
  rw [fenchelConjugate_entropyHEReal, gradient_entropyHEReal (expVec_mem_posOrthant ℓ),
    gradient_entropyHEReal (expVec_mem_posOrthant ℓ'), logVec_expVec, logVec_expVec] at hdual
  exact hdual.symm

/-- For all $\pi, \rho \in \mathcal{P}(\mathcal{T})$,
$D_{\mathrm{RKL}}(\pi, \rho) = D_{\mathrm{KL}}(\rho, \pi) = B_H(\rho, \pi) =
B_{H^*}(\log \pi, \log \rho)$. -/
theorem rklDivReal_eq_erealBregmanDiv_dualEntropyEReal [Fintype T] [Nonempty T]
    {π ρ : EuclideanSpace ℝ T} (hπ : π ∈ OpenSimplex T) (hρ : ρ ∈ OpenSimplex T) :
    rklDivReal (⇑π) (⇑ρ) = erealBregmanDiv dualEntropyEReal (logVec π) (logVec ρ) := by
  rw [rklDivReal_def, ← erealBregmanDiv_entropyHEReal_eq_discreteKLDiv_of_mem_openSimplex hρ hπ,
    erealBregmanDiv_dualEntropyEReal_eq_entropyHEReal, expVec_logVec hρ.1, expVec_logVec hπ.1]

/-! ### Linearity of Marginals and Restriction to $\mathcal{T}$ -/

lemma marginalX_add [Fintype Y] (π₁ π₂ : X × Y → ℝ) (x : X) :
    marginalX (π₁ + π₂) x = marginalX π₁ x + marginalX π₂ x := by
  simp [marginalX_apply, sum_add_distrib]

lemma marginalX_smul [Fintype Y] (c : ℝ) (π : X × Y → ℝ) (x : X) :
    marginalX (c • π) x = c * marginalX π x := by
  simp [marginalX_apply, ← mul_sum]

lemma marginalY_add [Fintype X] (π₁ π₂ : X × Y → ℝ) (y : Y) :
    marginalY (π₁ + π₂) y = marginalY π₁ y + marginalY π₂ y := by
  simp [marginalY_apply, sum_add_distrib]

lemma marginalY_smul [Fintype X] (c : ℝ) (π : X × Y → ℝ) (y : Y) :
    marginalY (c • π) y = c * marginalY π y := by
  simp [marginalY_apply, ← mul_sum]

namespace AlternatingMarkovChain

variable [Fintype X] [DecidableEq X] [Fintype Y] (M : AlternatingMarkovChain X Y)

/-- Restriction of a function $\pi : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$ to the support
subtype $\mathcal{T} = \mathrm{supp}(\pi_{\mathrm{ES}})$ in `EuclideanSpace ℝ M.SupportType`. -/
def restrictToT (π : X × Y → ℝ) : EuclideanSpace ℝ M.SupportType :=
  WithLp.toLp 2 (fun τ : M.SupportType ↦ π τ.1)

lemma restrictToT_def (π : X × Y → ℝ) :
    M.restrictToT π = WithLp.toLp 2 (fun τ : M.SupportType ↦ π τ.1) := by rfl

@[simp]
lemma restrictToT_apply (π : X × Y → ℝ) (τ : M.SupportType) :
    M.restrictToT π τ = π τ.1 := by rfl

/-- Zero-extension of a vector $p \in \mathbb{R}^{\mathcal{T}}$ to $\mathcal{X} \times
\mathcal{Y}$. -/
noncomputable def extendFromT (p : EuclideanSpace ℝ M.SupportType) (xy : X × Y) : ℝ :=
  if h : xy ∈ M.supportT then p ⟨xy, h⟩ else 0

@[simp]
lemma extendFromT_apply_of_mem (p : EuclideanSpace ℝ M.SupportType) {xy : X × Y}
    (h : xy ∈ M.supportT) :
    M.extendFromT p xy = p ⟨xy, h⟩ := by
  simp [extendFromT, h]

@[simp]
lemma extendFromT_apply_of_not_mem (p : EuclideanSpace ℝ M.SupportType) {xy : X × Y}
    (h : xy ∉ M.supportT) :
    M.extendFromT p xy = 0 := by
  simp [extendFromT, h]

@[simp]
theorem restrictToT_extendFromT (p : EuclideanSpace ℝ M.SupportType) :
    M.restrictToT (M.extendFromT p) = p := by
  ext ⟨xy, h⟩
  simp [h]

theorem extendFromT_restrictToT {π : X × Y → ℝ}
    (hsupp : ∀ xy ∉ M.supportT, π xy = 0) :
    M.extendFromT (M.restrictToT π) = π := by
  ext xy
  by_cases h : xy ∈ M.supportT
  · simp [h]
  · rw [M.extendFromT_apply_of_not_mem (M.restrictToT π) h, hsupp xy h]

theorem sum_restrictToT {π : X × Y → ℝ} (hsupp : ∀ xy ∉ M.supportT, π xy = 0) :
    ∑ τ : M.SupportType, M.restrictToT π τ = ∑ xy : X × Y, π xy := by
  classical
  simp only [restrictToT_apply]
  rw [← Finset.sum_subtype (univ.filter (· ∈ M.supportT)) (fun _ ↦ by simp)]
  refine sum_subset (subset_univ _) fun xy _ hnot ↦ ?_
  rw [mem_filter] at hnot
  exact hsupp xy fun h ↦ hnot ⟨mem_univ xy, h⟩

theorem sum_extendFromT (p : EuclideanSpace ℝ M.SupportType) :
    ∑ xy : X × Y, M.extendFromT p xy = totalMass p := by
  rw [← M.sum_restrictToT fun xy h ↦ M.extendFromT_apply_of_not_mem p h,
    M.restrictToT_extendFromT, totalMass_apply]

theorem discreteKLDiv_restrictToT {p q : X × Y → ℝ}
    (hp : ∀ xy ∉ M.supportT, p xy = 0) :
    discreteKLDiv (⇑(M.restrictToT p)) (⇑(M.restrictToT q)) = discreteKLDiv p q := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hzero : ∀ xy ∉ M.supportT, p xy * Real.log (p xy / q xy) = 0 := fun xy h ↦ by
    simp [hp xy h]
  exact M.sum_restrictToT (π := fun xy ↦ p xy * Real.log (p xy / q xy)) hzero

theorem rklDivReal_restrictToT {p q : X × Y → ℝ}
    (hq : ∀ xy ∉ M.supportT, q xy = 0) :
    rklDivReal (⇑(M.restrictToT p)) (⇑(M.restrictToT q)) = rklDivReal p q := by
  rw [rklDivReal_def, rklDivReal_def]
  exact M.discreteKLDiv_restrictToT hq

/-- The generalized Edwards-Sokal measure $\pi_{\mathrm{ES}}$ viewed as an element of
$\mathcal{P}(\mathcal{T})$. -/
noncomputable def piEST : EuclideanSpace ℝ M.SupportType :=
  M.restrictToT M.piES

lemma piEST_def : M.piEST = M.restrictToT M.piES := by rfl

@[simp]
lemma piEST_apply (τ : M.SupportType) : M.piEST τ = M.piES τ.1 := by rfl

theorem piES_eq_zero_of_not_mem_supportT {xy : X × Y} (h : xy ∉ M.supportT) :
    M.piES xy = 0 := by
  rw [mem_supportT_iff, not_lt] at h
  exact le_antisymm h (M.isProbDist_piES.nonneg xy)

@[simp]
theorem extendFromT_piEST : M.extendFromT M.piEST = M.piES :=
  M.extendFromT_restrictToT fun _ h ↦ M.piES_eq_zero_of_not_mem_supportT h

theorem piEST_mem_openSimplex : M.piEST ∈ OpenSimplex M.SupportType := by
  refine ⟨fun τ ↦ (M.mem_supportT_iff τ.1).mp τ.2, ?_⟩
  rw [totalMass_apply, piEST, M.sum_restrictToT fun _ h ↦ M.piES_eq_zero_of_not_mem_supportT h]
  exact M.isProbDist_piES.sum_eq_one

/-- Restricted half-step distribution $\pi_t \in \mathcal{P}(\mathcal{T})$. -/
def piSeqT (π₀ : X × Y → ℝ) (t : ℕ) : EuclideanSpace ℝ M.SupportType :=
  M.restrictToT (M.piSeq π₀ t)

lemma piSeqT_def (π₀ : X × Y → ℝ) (t : ℕ) :
    M.piSeqT π₀ t = M.restrictToT (M.piSeq π₀ t) := by rfl

@[simp]
lemma piSeqT_apply (π₀ : X × Y → ℝ) (t : ℕ) (τ : M.SupportType) :
    M.piSeqT π₀ t τ = M.piSeq π₀ t τ.1 := by rfl

theorem extendFromT_piSeqT {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    M.extendFromT (M.piSeqT π₀ t) = M.piSeq π₀ t :=
  M.extendFromT_restrictToT fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht h

theorem piSeqT_mem_openSimplex {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    M.piSeqT π₀ t ∈ OpenSimplex M.SupportType := by
  refine ⟨fun τ ↦ M.piSeq_pos_of_mem_supportT hπ₀ ht τ.2, ?_⟩
  rw [totalMass_apply, piSeqT,
    M.sum_restrictToT fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht h]
  exact (M.isProbDist_piSeq hπ₀ t).sum_eq_one

/-! ### Sets $S_1, S_2$ and Lemma 1.5 (`lem-convexity`) -/

/-- Set $S_1 \subseteq \mathcal{P}(\mathcal{T})$ of distributions on $\mathcal{T}$ with
$y|x$-conditionals equal to $P[y|x]$. -/
def S1 : Set (EuclideanSpace ℝ M.SupportType) :=
  {p ∈ OpenSimplex M.SupportType |
    ∀ τ : M.SupportType, p τ = M.P_yx τ.1.1 τ.1.2 * marginalX (M.extendFromT p) τ.1.1}

@[simp]
lemma mem_S1_iff {p : EuclideanSpace ℝ M.SupportType} :
    p ∈ M.S1 ↔ p ∈ OpenSimplex M.SupportType ∧
      ∀ τ : M.SupportType, p τ = M.P_yx τ.1.1 τ.1.2 * marginalX (M.extendFromT p) τ.1.1 := by rfl

/-- Set $S_2 \subseteq \mathcal{P}(\mathcal{T})$ of distributions on $\mathcal{T}$ with
$x|y$-conditionals equal to $P[x|y]$. -/
def S2 : Set (EuclideanSpace ℝ M.SupportType) :=
  {p ∈ OpenSimplex M.SupportType |
    ∀ τ : M.SupportType, p τ = M.P_xy τ.1.2 τ.1.1 * marginalY (M.extendFromT p) τ.1.2}

@[simp]
lemma mem_S2_iff {p : EuclideanSpace ℝ M.SupportType} :
    p ∈ M.S2 ↔ p ∈ OpenSimplex M.SupportType ∧
      ∀ τ : M.SupportType, p τ = M.P_xy τ.1.2 τ.1.1 * marginalY (M.extendFromT p) τ.1.2 := by rfl

theorem S1_subset_openSimplex : M.S1 ⊆ OpenSimplex M.SupportType :=
  fun _ hp ↦ hp.1

theorem S2_subset_openSimplex : M.S2 ⊆ OpenSimplex M.SupportType :=
  fun _ hp ↦ hp.1

theorem eq_P_yx_mul_marginalX_of_mem_S1 {p : EuclideanSpace ℝ M.SupportType} (hp : p ∈ M.S1)
    (τ : M.SupportType) :
    p τ = M.P_yx τ.1.1 τ.1.2 * marginalX (M.extendFromT p) τ.1.1 :=
  hp.2 τ

theorem eq_P_xy_mul_marginalY_of_mem_S2 {p : EuclideanSpace ℝ M.SupportType} (hp : p ∈ M.S2)
    (τ : M.SupportType) :
    p τ = M.P_xy τ.1.2 τ.1.1 * marginalY (M.extendFromT p) τ.1.2 :=
  hp.2 τ

theorem extendFromT_eq_P_yx_mul_marginalX_of_mem_S1 {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S1) (x : X) (y : Y) :
    M.extendFromT p (x, y) = M.P_yx x y * marginalX (M.extendFromT p) x := by
  by_cases h : (x, y) ∈ M.supportT
  · rw [M.extendFromT_apply_of_mem p h]
    exact hp.2 ⟨(x, y), h⟩
  · rw [M.extendFromT_apply_of_not_mem p h, M.P_yx_eq_zero_of_not_mem_supportT h, zero_mul]

theorem extendFromT_eq_P_xy_mul_marginalY_of_mem_S2 {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S2) (x : X) (y : Y) :
    M.extendFromT p (x, y) = M.P_xy y x * marginalY (M.extendFromT p) y := by
  by_cases h : (x, y) ∈ M.supportT
  · rw [M.extendFromT_apply_of_mem p h]
    exact hp.2 ⟨(x, y), h⟩
  · rw [M.extendFromT_apply_of_not_mem p h, M.P_xy_eq_zero_of_not_mem_supportT h, zero_mul]

theorem isProbDist_extendFromT_of_mem_openSimplex {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ OpenSimplex M.SupportType) :
    IsProbDist (M.extendFromT p) := by
  rw [isProbDist_iff]
  refine ⟨fun xy ↦ ?_, ?_⟩
  · by_cases h : xy ∈ M.supportT
    · rw [M.extendFromT_apply_of_mem p h]
      exact (hp.1 ⟨xy, h⟩).le
    · rw [M.extendFromT_apply_of_not_mem p h]
  · rw [M.sum_extendFromT, hp.2]

theorem piEST_mem_S1 : M.piEST ∈ M.S1 := by
  refine ⟨M.piEST_mem_openSimplex, fun τ ↦ ?_⟩
  rw [piEST_apply, M.extendFromT_piEST, M.piES_eq_P_yx_mul_muES, muES_apply]

theorem piEST_mem_S2 : M.piEST ∈ M.S2 := by
  refine ⟨M.piEST_mem_openSimplex, fun τ ↦ ?_⟩
  rw [piEST_apply, M.extendFromT_piEST, M.piES_eq_P_xy_mul_nuES, nuES_apply]

/-- The intersection $S_1 \cap S_2$ is the singleton $\{\pi_{\mathrm{ES}}\}$. -/
theorem S1_inter_S2_eq_singleton_piEST :
    M.S1 ∩ M.S2 = {M.piEST} := by
  ext p
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp1, hp2⟩
    have hcompat : IsCompatibleCoupling M.P_yx M.P_xy (M.extendFromT p) := by
      rw [isCompatibleCoupling_iff]
      refine ⟨M.isProbDist_extendFromT_of_mem_openSimplex hp1.1, ?_, ?_⟩
      · ext ⟨x, y⟩
        rw [resampleYGivenX_apply]
        exact (M.extendFromT_eq_P_yx_mul_marginalX_of_mem_S1 hp1 x y).symm
      · ext ⟨x, y⟩
        rw [resampleXGivenY_apply]
        exact (M.extendFromT_eq_P_xy_mul_marginalY_of_mem_S2 hp2 x y).symm
    have hext : M.extendFromT p = M.piES := M.eq_piES_of_isCompatibleCoupling hcompat
    rw [← M.restrictToT_extendFromT p, hext, piEST]
  · rintro rfl
    exact ⟨M.piEST_mem_S1, M.piEST_mem_S2⟩

lemma extendFromT_add (p q : EuclideanSpace ℝ M.SupportType) :
    M.extendFromT (p + q) = M.extendFromT p + M.extendFromT q := by
  ext xy
  by_cases h : xy ∈ M.supportT <;> simp [h]

lemma extendFromT_smul (c : ℝ) (p : EuclideanSpace ℝ M.SupportType) :
    M.extendFromT (c • p) = c • M.extendFromT p := by
  ext xy
  by_cases h : xy ∈ M.supportT <;> simp [h]

/-- The matching-conditional set $S_1$ is convex. -/
theorem convex_S1 : Convex ℝ M.S1 := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_openSimplex hp.1 hq.1 ha hb hab, fun τ ↦ ?_⟩
  rw [M.extendFromT_add, M.extendFromT_smul, M.extendFromT_smul, marginalX_add,
    marginalX_smul, marginalX_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp.2 τ, hq.2 τ]
  ring

/-- The matching-conditional set $S_2$ is convex. -/
theorem convex_S2 : Convex ℝ M.S2 := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_openSimplex hp.1 hq.1 ha hb hab, fun τ ↦ ?_⟩
  rw [M.extendFromT_add, M.extendFromT_smul, M.extendFromT_smul, marginalY_add,
    marginalY_smul, marginalY_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp.2 τ, hq.2 τ]
  ring

/-! ### Lemma 2.7 (`lem-doubly-autoparallel`): Affine Structure of $\log \widetilde{S}_1, S_2$ -/

/-- Basis probability distribution $\mu_x \in \overline{\mathcal{P}(\mathcal{T})}$ with Dirac
$\mathcal{X}$-marginal at $x$ and $y|x$-conditional $P[y|x]$. -/
def basisMu (x : X) : EuclideanSpace ℝ M.SupportType :=
  WithLp.toLp 2 (fun τ : M.SupportType ↦ if τ.1.1 = x then M.P_yx x τ.1.2 else 0)

@[simp]
lemma basisMu_apply (x : X) (τ : M.SupportType) :
    M.basisMu x τ = if τ.1.1 = x then M.P_yx x τ.1.2 else 0 := by rfl

/-- Basis probability distribution $\nu_y \in \overline{\mathcal{P}(\mathcal{T})}$ with Dirac
$\mathcal{Y}$-marginal at $y$ and $x|y$-conditional $P[x|y]$. -/
noncomputable def basisNu (y : Y) : EuclideanSpace ℝ M.SupportType :=
  by
    classical
    exact WithLp.toLp 2 (fun τ : M.SupportType ↦ if τ.1.2 = y then M.P_xy y τ.1.1 else 0)

@[simp]
lemma basisNu_apply (y : Y) (τ : M.SupportType) :
    M.basisNu y τ = by classical exact if τ.1.2 = y then M.P_xy y τ.1.1 else 0 := by rfl

lemma sum_smul_basisMu_apply (t : X → ℝ) (τ : M.SupportType) :
    (∑ x : X, t x • M.basisMu x) τ = t τ.1.1 * M.P_yx τ.1.1 τ.1.2 := by
  have hsum : (∑ x : X, t x • M.basisMu x) τ = ∑ x : X, t x * M.basisMu x τ := by
    simp [smul_eq_mul]
  rw [hsum, Finset.sum_eq_single τ.1.1]
  · simp [basisMu_apply]
  · intro x _ hne
    simp [basisMu_apply, Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ τ.1.1) h

lemma sum_smul_basisNu_apply (s : Y → ℝ) (τ : M.SupportType) :
    (∑ y : Y, s y • M.basisNu y) τ = s τ.1.2 * M.P_xy τ.1.2 τ.1.1 := by
  classical
  have hsum : (∑ y : Y, s y • M.basisNu y) τ = ∑ y : Y, s y * M.basisNu y τ := by
    simp [smul_eq_mul]
  rw [hsum, Finset.sum_eq_single τ.1.2]
  · simp [basisNu_apply]
  · intro y _ hne
    simp [basisNu_apply, Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ τ.1.2) h

theorem marginalX_extendFromT_of_factor (t : X → ℝ) :
    marginalX (M.extendFromT (∑ x : X, t x • M.basisMu x)) = t := by
  ext x
  rw [marginalX_apply]
  have hterm : ∀ y : Y,
      M.extendFromT (∑ x' : X, t x' • M.basisMu x') (x, y) = t x * M.P_yx x y := fun y ↦ by
    by_cases h : (x, y) ∈ M.supportT
    · rw [M.extendFromT_apply_of_mem _ h, M.sum_smul_basisMu_apply]
    · rw [M.extendFromT_apply_of_not_mem _ h, M.P_yx_eq_zero_of_not_mem_supportT h, mul_zero]
  simp_rw [hterm, ← mul_sum, M.hP_yx.row_sum x, mul_one]

theorem marginalY_extendFromT_of_factor (s : Y → ℝ) :
    marginalY (M.extendFromT (∑ y : Y, s y • M.basisNu y)) = s := by
  ext y
  rw [marginalY_apply]
  have hterm : ∀ x : X,
      M.extendFromT (∑ y' : Y, s y' • M.basisNu y') (x, y) = s y * M.P_xy y x := fun x ↦ by
    by_cases h : (x, y) ∈ M.supportT
    · rw [M.extendFromT_apply_of_mem _ h, M.sum_smul_basisNu_apply]
    · rw [M.extendFromT_apply_of_not_mem _ h, M.P_xy_eq_zero_of_not_mem_supportT h, mul_zero]
  simp_rw [hterm, ← mul_sum, M.hP_xy.row_sum y, mul_one]

/-- Strictly positive convex-combination characterization of $S_1$ in terms of the basis
distributions $\{\mu_x\}_{x \in \mathcal{X}}$. -/
theorem mem_S1_iff_exists_sum_basisMu {p : EuclideanSpace ℝ M.SupportType} :
    p ∈ M.S1 ↔
      ∃ w : X → ℝ, (∀ x : X, 0 < w x) ∧ (∑ x : X, w x = 1) ∧
        p = ∑ x : X, w x • M.basisMu x := by
  constructor
  · intro hp
    refine ⟨marginalX (M.extendFromT p), fun x ↦ ?_, ?_, ?_⟩
    · have hp_prob := M.isProbDist_extendFromT_of_mem_openSimplex hp.1
      have hsupp : suppDist (M.extendFromT p) = M.supportT := by
        ext xy
        by_cases h : xy ∈ M.supportT
        · simp [h, hp.1.1 ⟨xy, h⟩]
        · simp [h]
      exact M.marginalX_pos_of_suppDist_eq_supportT hp_prob.nonneg hsupp x
    · rw [sum_marginalX, M.sum_extendFromT, hp.1.2]
    · ext τ
      rw [M.sum_smul_basisMu_apply, hp.2 τ, mul_comm]
  · rintro ⟨w, hw_pos, hw_sum, rfl⟩
    have hmarg := M.marginalX_extendFromT_of_factor w
    refine ⟨⟨fun τ ↦ ?_, ?_⟩, fun τ ↦ ?_⟩
    · rw [M.sum_smul_basisMu_apply]
      exact mul_pos (hw_pos τ.1.1) ((M.mem_supportT_iff_P_yx_pos τ.1.1 τ.1.2).mp τ.2)
    · rw [← M.sum_extendFromT, ← sum_marginalX, hmarg, hw_sum]
    · rw [M.sum_smul_basisMu_apply, hmarg, mul_comm]

/-- Strictly positive convex-combination characterization of $S_2$ in terms of the basis
distributions $\{\nu_y\}_{y \in \mathcal{Y}}$. -/
theorem mem_S2_iff_exists_sum_basisNu {p : EuclideanSpace ℝ M.SupportType} :
    p ∈ M.S2 ↔
      ∃ w : Y → ℝ, (∀ y : Y, 0 < w y) ∧ (∑ y : Y, w y = 1) ∧
        p = ∑ y : Y, w y • M.basisNu y := by
  constructor
  · intro hp
    refine ⟨marginalY (M.extendFromT p), fun y ↦ ?_, ?_, ?_⟩
    · have hp_prob := M.isProbDist_extendFromT_of_mem_openSimplex hp.1
      have hsupp : suppDist (M.extendFromT p) = M.supportT := by
        ext xy
        by_cases h : xy ∈ M.supportT
        · simp [h, hp.1.1 ⟨xy, h⟩]
        · simp [h]
      exact M.marginalY_pos_of_suppDist_eq_supportT hp_prob.nonneg hsupp y
    · rw [sum_marginalY, M.sum_extendFromT, hp.1.2]
    · ext τ
      rw [M.sum_smul_basisNu_apply, hp.2 τ, mul_comm]
  · rintro ⟨w, hw_pos, hw_sum, rfl⟩
    have hmarg := M.marginalY_extendFromT_of_factor w
    refine ⟨⟨fun τ ↦ ?_, ?_⟩, fun τ ↦ ?_⟩
    · rw [M.sum_smul_basisNu_apply]
      exact mul_pos (hw_pos τ.1.2) ((M.mem_supportT_iff_P_xy_pos τ.1.1 τ.1.2).mp τ.2)
    · rw [← M.sum_extendFromT, ← sum_marginalY, hmarg, hw_sum]
    · rw [M.sum_smul_basisNu_apply, hmarg, mul_comm]

/-- Positive-cone representation of $\widetilde{S}_1$:
$\widetilde{S}_1 = \{\sum_{x \in \mathcal{X}} t_x \mu_x \mid \forall x, t_x > 0\}$. -/
theorem mem_denormalize_S1_iff {u : EuclideanSpace ℝ M.SupportType} :
    u ∈ denormalize M.S1 ↔
      ∃ t : X → ℝ, (∀ x : X, 0 < t x) ∧ u = ∑ x : X, t x • M.basisMu x := by
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    obtain ⟨w, hw_pos, _, rfl⟩ := M.mem_S1_iff_exists_sum_basisMu.mp hp
    refine ⟨fun x ↦ c * w x, fun x ↦ mul_pos hc (hw_pos x), ?_⟩
    rw [Finset.smul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul]
  · rintro ⟨t, ht_pos, rfl⟩
    have : Nonempty X := ⟨(Classical.arbitrary M.SupportType).1.1⟩
    set c : ℝ := ∑ x : X, t x
    have hc_pos : 0 < c := sum_pos (fun x _ ↦ ht_pos x) univ_nonempty
    set p : EuclideanSpace ℝ M.SupportType := ∑ x : X, (c⁻¹ * t x) • M.basisMu x
    have hp_mem : p ∈ M.S1 := by
      rw [M.mem_S1_iff_exists_sum_basisMu]
      refine ⟨fun x ↦ c⁻¹ * t x, fun x ↦ mul_pos (inv_pos.mpr hc_pos) (ht_pos x), ?_, rfl⟩
      rw [← mul_sum, inv_mul_cancel₀ hc_pos.ne']
    refine ⟨c, hc_pos, p, hp_mem, ?_⟩
    dsimp only [p]
    rw [Finset.smul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul, mul_inv_cancel_left₀ hc_pos.ne']

/-- Positive-cone representation of $\widetilde{S}_2$:
$\widetilde{S}_2 = \{\sum_{y \in \mathcal{Y}} s_y \nu_y \mid \forall y, s_y > 0\}$. -/
theorem mem_denormalize_S2_iff {u : EuclideanSpace ℝ M.SupportType} :
    u ∈ denormalize M.S2 ↔
      ∃ s : Y → ℝ, (∀ y : Y, 0 < s y) ∧ u = ∑ y : Y, s y • M.basisNu y := by
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    obtain ⟨w, hw_pos, _, rfl⟩ := M.mem_S2_iff_exists_sum_basisNu.mp hp
    refine ⟨fun y ↦ c * w y, fun y ↦ mul_pos hc (hw_pos y), ?_⟩
    rw [Finset.smul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [smul_smul]
  · rintro ⟨s, hs_pos, rfl⟩
    have : Nonempty Y := ⟨(Classical.arbitrary M.SupportType).1.2⟩
    set c : ℝ := ∑ y : Y, s y
    have hc_pos : 0 < c := sum_pos (fun y _ ↦ hs_pos y) univ_nonempty
    set p : EuclideanSpace ℝ M.SupportType := ∑ y : Y, (c⁻¹ * s y) • M.basisNu y
    have hp_mem : p ∈ M.S2 := by
      rw [M.mem_S2_iff_exists_sum_basisNu]
      refine ⟨fun y ↦ c⁻¹ * s y, fun y ↦ mul_pos (inv_pos.mpr hc_pos) (hs_pos y), ?_, rfl⟩
      rw [← mul_sum, inv_mul_cancel₀ hc_pos.ne']
    refine ⟨c, hc_pos, p, hp_mem, ?_⟩
    dsimp only [p]
    rw [Finset.smul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [smul_smul, mul_inv_cancel_left₀ hc_pos.ne']

/-- Linear parametrization of $\log \widetilde{S}_1$:
$\log \widetilde{S}_1 = \{\tau \in \mathcal{T} \mapsto c(\tau_1) + \log P[\tau_2 | \tau_1] \mid
c \in \mathbb{R}^{\mathcal{X}}\}$. -/
theorem mem_logDenormalize_S1_iff {ℓ : EuclideanSpace ℝ M.SupportType} :
    ℓ ∈ logDenormalize M.S1 ↔
      ∃ c : X → ℝ, ∀ τ : M.SupportType, ℓ τ = c τ.1.1 + Real.log (M.P_yx τ.1.1 τ.1.2) := by
  rw [mem_logDenormalize_iff_expVec_mem M.S1_subset_openSimplex, M.mem_denormalize_S1_iff]
  constructor
  · rintro ⟨t, ht_pos, h⟩
    refine ⟨fun x ↦ Real.log (t x), fun τ ↦ ?_⟩
    have hPy : 0 < M.P_yx τ.1.1 τ.1.2 := (M.mem_supportT_iff_P_yx_pos τ.1.1 τ.1.2).mp τ.2
    have hτ : Real.exp (ℓ τ) = t τ.1.1 * M.P_yx τ.1.1 τ.1.2 := by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ M.SupportType ↦ v τ) h
      simpa only [expVec_apply, M.sum_smul_basisMu_apply] using h1
    have hlog := congr_arg Real.log hτ
    rwa [Real.log_exp, Real.log_mul (ht_pos τ.1.1).ne' hPy.ne'] at hlog
  · rintro ⟨c, hc⟩
    refine ⟨fun x ↦ Real.exp (c x), fun x ↦ Real.exp_pos (c x), ?_⟩
    ext τ
    have hPy : 0 < M.P_yx τ.1.1 τ.1.2 := (M.mem_supportT_iff_P_yx_pos τ.1.1 τ.1.2).mp τ.2
    rw [expVec_apply, M.sum_smul_basisMu_apply, hc τ, Real.exp_add, Real.exp_log hPy]

/-- Linear parametrization of $\log \widetilde{S}_2$:
$\log \widetilde{S}_2 = \{\tau \in \mathcal{T} \mapsto d(\tau_2) + \log P[\tau_1 | \tau_2] \mid
d \in \mathbb{R}^{\mathcal{Y}}\}$. -/
theorem mem_logDenormalize_S2_iff {ℓ : EuclideanSpace ℝ M.SupportType} :
    ℓ ∈ logDenormalize M.S2 ↔
      ∃ d : Y → ℝ, ∀ τ : M.SupportType, ℓ τ = d τ.1.2 + Real.log (M.P_xy τ.1.2 τ.1.1) := by
  rw [mem_logDenormalize_iff_expVec_mem M.S2_subset_openSimplex, M.mem_denormalize_S2_iff]
  constructor
  · rintro ⟨s, hs_pos, h⟩
    refine ⟨fun y ↦ Real.log (s y), fun τ ↦ ?_⟩
    have hPx : 0 < M.P_xy τ.1.2 τ.1.1 := (M.mem_supportT_iff_P_xy_pos τ.1.1 τ.1.2).mp τ.2
    have hτ : Real.exp (ℓ τ) = s τ.1.2 * M.P_xy τ.1.2 τ.1.1 := by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ M.SupportType ↦ v τ) h
      simpa only [expVec_apply, M.sum_smul_basisNu_apply] using h1
    have hlog := congr_arg Real.log hτ
    rwa [Real.log_exp, Real.log_mul (hs_pos τ.1.2).ne' hPx.ne'] at hlog
  · rintro ⟨d, hd⟩
    refine ⟨fun y ↦ Real.exp (d y), fun y ↦ Real.exp_pos (d y), ?_⟩
    ext τ
    have hPx : 0 < M.P_xy τ.1.2 τ.1.1 := (M.mem_supportT_iff_P_xy_pos τ.1.1 τ.1.2).mp τ.2
    rw [expVec_apply, M.sum_smul_basisNu_apply, hd τ, Real.exp_add, Real.exp_log hPx]

/-- Linear map $c \in \mathbb{R}^{\mathcal{X}} \mapsto (\tau \in \mathcal{T} \mapsto c(\tau_1))$. -/
def projXLinearMap : (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ M.SupportType where
  toFun c := WithLp.toLp 2 (fun τ : M.SupportType ↦ c τ.1.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma projXLinearMap_apply (c : X → ℝ) (τ : M.SupportType) :
    M.projXLinearMap c τ = c τ.1.1 := by rfl

/-- Linear map $d \in \mathbb{R}^{\mathcal{Y}} \mapsto (\tau \in \mathcal{T} \mapsto d(\tau_2))$. -/
def projYLinearMap : (Y → ℝ) →ₗ[ℝ] EuclideanSpace ℝ M.SupportType where
  toFun d := WithLp.toLp 2 (fun τ : M.SupportType ↦ d τ.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma projYLinearMap_apply (d : Y → ℝ) (τ : M.SupportType) :
    M.projYLinearMap d τ = d τ.1.2 := by rfl

/-- The affine subspace of `EuclideanSpace ℝ M.SupportType` representing $\log \widetilde{S}_1$. -/
noncomputable def logS1AffineSubspace : AffineSubspace ℝ (EuclideanSpace ℝ M.SupportType) :=
  AffineSubspace.mk'
    (WithLp.toLp 2 (fun τ : M.SupportType ↦ Real.log (M.P_yx τ.1.1 τ.1.2)))
    (LinearMap.range M.projXLinearMap)

/-- The affine subspace of `EuclideanSpace ℝ M.SupportType` representing $\log \widetilde{S}_2$. -/
noncomputable def logS2AffineSubspace : AffineSubspace ℝ (EuclideanSpace ℝ M.SupportType) :=
  AffineSubspace.mk'
    (WithLp.toLp 2 (fun τ : M.SupportType ↦ Real.log (M.P_xy τ.1.2 τ.1.1)))
    (LinearMap.range M.projYLinearMap)

/-- The logarithmic denormalization $\log \widetilde{S}_1$ of $S_1$ is an affine subspace of
$\mathbb{R}^{\mathcal{T}}$. -/
theorem logDenormalize_S1_eq_affineSubspace :
    logDenormalize M.S1 = (M.logS1AffineSubspace : Set (EuclideanSpace ℝ M.SupportType)) := by
  ext ℓ
  rw [M.mem_logDenormalize_S1_iff, SetLike.mem_coe, logS1AffineSubspace,
    AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext τ
    simp [hc τ]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun τ ↦ ?_⟩
    have hτ := congr_arg (fun v : EuclideanSpace ℝ M.SupportType ↦ v τ) hc
    simp only [projXLinearMap_apply, PiLp.sub_apply] at hτ
    linarith

/-- The logarithmic denormalization $\log \widetilde{S}_2$ of $S_2$ is an affine subspace of
$\mathbb{R}^{\mathcal{T}}$. -/
theorem logDenormalize_S2_eq_affineSubspace :
    logDenormalize M.S2 = (M.logS2AffineSubspace : Set (EuclideanSpace ℝ M.SupportType)) := by
  ext ℓ
  rw [M.mem_logDenormalize_S2_iff, SetLike.mem_coe, logS2AffineSubspace,
    AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    ext τ
    simp [hd τ]
  · rintro ⟨d, hd⟩
    refine ⟨d, fun τ ↦ ?_⟩
    have hτ := congr_arg (fun v : EuclideanSpace ℝ M.SupportType ↦ v τ) hd
    simp only [projYLinearMap_apply, PiLp.sub_apply] at hτ
    linarith

theorem convex_logDenormalize_S1 : Convex ℝ (logDenormalize M.S1) := by
  rw [M.logDenormalize_S1_eq_affineSubspace]
  exact M.logS1AffineSubspace.convex

theorem convex_logDenormalize_S2 : Convex ℝ (logDenormalize M.S2) := by
  rw [M.logDenormalize_S2_eq_affineSubspace]
  exact M.logS2AffineSubspace.convex

end AlternatingMarkovChain

end Papers.arxiv_2410_12721
