module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.RepresentationTheory.Symmetric.PlethysmHeisenberg
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import Papers.arxiv_2403_18141.LaurentKernel

import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Shifted Schur Configurations, Okounkov Specializations, Jacobi--Trudi, and Skew Cauchy Sums

This module formalizes shifted configurations $\mathfrak{S}_n(\lambda)$, Okounkov's specialization
$\Lambda_{\mathbb{C}} \to \mathbb{C}$ ($p_k \mapsto k t_k$), specialized Schur and skew Schur
functions $s_\lambda(t)$ and $s_{\lambda \setminus \mu}(t)$ with Jacobi--Trudi determinantal
formulas, single-variable Miwa evaluations, elementary-Schur differential shifts for $t + \{z\}$,
partition generating-series summability, and homogeneous Cauchy and skew Cauchy identities from
Pierre Lazag (`arXiv:2403.18141v3`, Sections 1.1 and 2.1--2.2).

## Main declarations

* `Papers.«arxiv-2403.18141».shiftedSchurConfig`,
  `Papers.«arxiv-2403.18141».mem_shiftedSchurConfig_zero_iff_occ`: shifted configuration
  $\mathfrak{S}_n(\lambda)$ and Maya-state compatibility.
* `Papers.«arxiv-2403.18141».okounkovEval`, `Papers.«arxiv-2403.18141».schurSpec`,
  `Papers.«arxiv-2403.18141».skewSchurSpec`, `Papers.«arxiv-2403.18141».hsymmSpec`: Okounkov
  specialization, Newton identity `hsymmSpec_natCast_eq_gammaCoeff`, Jacobi--Trudi formulas
  `schurSpec_eq_det_hsymmSpec` and `skewSchurSpec_eq_det_hsymmSpec`, `schurSpec_shiftUnit`, and
  Miwa Taylor expansion `okounkovEval_add_shiftUnit`.
* `Papers.«arxiv-2403.18141».summable_pow_card_youngDiagram`,
  `Papers.«arxiv-2403.18141».sum_skewSchurSpec_mul_eq`,
  `Papers.«arxiv-2403.18141».sum_schurSpec_mul_eq_gammaCoeff`: partition summability and
  homogeneous skew Cauchy and Cauchy identities.

## Source correspondence

* Section 1.1 differential-shift remark (`2D_Toda_mult._schur._main_1_.tex:179--185`):
  `okounkovEval_add_shiftUnit`.
* Section 2.1--2.2 (`2D_Toda_mult._schur._main_1_.tex:210--252`): `shiftedSchurConfig`,
  `okounkovEval`, `schurSpec`, `skewSchurSpec`, `schurSpec_eq_det_hsymmSpec`,
  `skewSchurSpec_eq_det_hsymmSpec`.

## Source notes

* Section 2.1 (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex:232`) writes
  $p_k \mapsto \frac{1}{k} t_k$; matching $Z_{t,t'} = \exp(\sum_{n \ge 1} n t_n t'_n)$,
  $\gamma(z, t)$, and $\{z\}_k = z^k / k$ requires $p_k \mapsto k t_k$ (`okounkovEval`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex DirectSum Filter Finset MvPolynomial Topology

/-- Countability of `YoungDiagram` via its sorted row-length list equivalence. -/
scoped instance instCountableYoungDiagram : Countable YoungDiagram :=
  Countable.of_equiv _ YoungDiagram.equivListRowLens.symm

/-- Decidable equality on `YoungDiagram` via its finite set of cells. -/
scoped instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells = ν.cells) YoungDiagram.ext_iff.symm

/-! ### 1. Shifted half-integer configuration $\mathfrak{S}_n(\lambda)$ -/

/-- Shifted half-integer configuration $\mathfrak{S}_n(\mu) = \{\mu_{j+1} - (j + 1) + 1/2 + n :
j \ge 0\} \subset \mathbb{Z}'$ of a Young diagram `μ` at charge shift `n`. -/
def shiftedSchurConfig (n : ℤ) (μ : YoungDiagram) : Set HalfInt :=
  Set.range fun j : ℕ ↦ ⟨(μ.rowLen j : ℤ) - (j : ℤ) - 1 + n⟩

/-- Definitional expansion of `shiftedSchurConfig`. -/
lemma shiftedSchurConfig_def (n : ℤ) (μ : YoungDiagram) :
    shiftedSchurConfig n μ = Set.range fun j : ℕ ↦ ⟨(μ.rowLen j : ℤ) - (j : ℤ) - 1 + n⟩ := by rfl

/-- Membership characterization for `shiftedSchurConfig n μ`. -/
@[simp, grind =]
theorem mem_shiftedSchurConfig_iff (n : ℤ) (μ : YoungDiagram) (x : HalfInt) :
    x ∈ shiftedSchurConfig n μ ↔ ∃ j : ℕ, (μ.rowLen j : ℤ) - (j : ℤ) - 1 + n = x.toInt := by
  simp [shiftedSchurConfig_def, HalfInt.ext_iff]

/-- The shifted configuration of `⊥` is $\{x \in \mathbb{Z}' : \lfloor x \rfloor < n\}$. -/
@[simp, grind =]
theorem shiftedSchurConfig_bot (n : ℤ) :
    shiftedSchurConfig n ⊥ = {x : HalfInt | x.toInt < n} := by
  ext x; rw [mem_shiftedSchurConfig_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ⟨(n - 1 - x.toInt).toNat, ?_⟩⟩ <;>
    (rw [YoungDiagram.rowLen_bot] at *; omega)

/-- Integer shift covariance: $x \in \mathfrak{S}_n(\mu) \iff x - n \in \mathfrak{S}_0(\mu)$. -/
theorem shiftedSchurConfig_addInt (n : ℤ) (μ : YoungDiagram) (x : HalfInt) :
    x ∈ shiftedSchurConfig n μ ↔ x.addInt (-n) ∈ shiftedSchurConfig 0 μ := by
  rw [mem_shiftedSchurConfig_iff, mem_shiftedSchurConfig_iff, HalfInt.addInt_toInt]
  exact exists_congr fun _ ↦ by omega

/-- Compatibility between `shiftedSchurConfig 0 μ` and `LaurentSeries.mayaOfYoungDiagram μ`:
$x \in \mathfrak{S}_0(\mu)$ iff site $\lfloor -x \rfloor$ is occupied in `mayaOfYoungDiagram μ`. -/
theorem mem_shiftedSchurConfig_zero_iff_occ (μ : YoungDiagram) (x : HalfInt) :
    x ∈ shiftedSchurConfig 0 μ ↔ (LaurentSeries.mayaOfYoungDiagram μ).occ (-x).toInt = true := by
  rw [mem_shiftedSchurConfig_iff, LaurentSeries.occ_mayaOfYoungDiagram_iff, HalfInt.neg_toInt]
  exact exists_congr fun _ ↦ by omega

/-! ### 2. Okounkov specialization on `TauCeti.SymmetricFunction ℂ` -/

/-- Okounkov algebra homomorphism $\Lambda_{\mathbb{C}} \to \mathbb{C}$ ($p_k \mapsto k t_k$). -/
noncomputable def okounkovEval (t : ParamSeq) : TauCeti.SymmetricFunction ℂ →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval fun k : ℕ+ ↦ (k : ℂ) * t k).comp
    (TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm.toAlgHom

/-- Definitional expansion of `okounkovEval`. -/
lemma okounkovEval_def (t : ParamSeq) :
    okounkovEval t = (MvPolynomial.aeval fun k : ℕ+ ↦ (k : ℂ) * t k).comp
      (TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm.toAlgHom := by rfl

/-- Evaluation of `okounkovEval t` on the $k$-th power-sum symmetric function $p_k$. -/
@[simp, grind =]
theorem okounkovEval_stablePsum (t : ParamSeq) (k : ℕ+) :
    okounkovEval t (DirectSum.of _ (k : ℕ) (TauCeti.stablePsum ℂ k.ne_zero)) = (k : ℂ) * t k := by
  simp [okounkovEval_def]

/-- Specialized Schur function $s_\mu(t) \in \mathbb{C}$ under `okounkovEval t`. -/
noncomputable def schurSpec (μ : YoungDiagram) (t : ParamSeq) : ℂ :=
  okounkovEval t (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ)))

/-- Definitional expansion of `schurSpec`. -/
lemma schurSpec_def (μ : YoungDiagram) (t : ParamSeq) :
    schurSpec μ t = okounkovEval t
      (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))) := by rfl

/-- Specialized skew Schur function $s_{\lambda \setminus \mu}(t)$ under `okounkovEval t`. -/
noncomputable def skewSchurSpec (μ lam : YoungDiagram) (t : ParamSeq) : ℂ :=
  okounkovEval t (DirectSum.of _ (lam.card - μ.card) (TauCeti.stableSkewSchur ℂ μ lam))

/-- Definitional expansion of `skewSchurSpec`. -/
lemma skewSchurSpec_def (μ lam : YoungDiagram) (t : ParamSeq) :
    skewSchurSpec μ lam t = okounkovEval t
      (DirectSum.of _ (lam.card - μ.card) (TauCeti.stableSkewSchur ℂ μ lam)) := by rfl

/-- Specialized integer-indexed complete homogeneous symmetric function $h_k(t) \in \mathbb{C}$
($h_k(t) = 0$ for $k < 0$). -/
noncomputable def hsymmSpec (k : ℤ) (t : ParamSeq) : ℂ :=
  if 0 ≤ k then okounkovEval t (DirectSum.of _ k.toNat (TauCeti.stableHsymm ℂ k.toNat)) else 0

/-- Definitional expansion of `hsymmSpec`. -/
lemma hsymmSpec_def (k : ℤ) (t : ParamSeq) :
    hsymmSpec k t = if 0 ≤ k then
      okounkovEval t (DirectSum.of _ k.toNat (TauCeti.stableHsymm ℂ k.toNat)) else 0 := by rfl

/-- For $k < 0$, `hsymmSpec k t` vanishes. -/
@[simp, grind =]
theorem hsymmSpec_of_neg {k : ℤ} (hk : k < 0) (t : ParamSeq) : hsymmSpec k t = 0 := by
  rw [hsymmSpec_def, ite_eq_right (not_le.mpr hk)]

/-- Homogeneous parameter scaling $(r \cdot t)_k = r^k t_k$. -/
noncomputable def scaleParam (r : ℂ) (t : ParamSeq) : ParamSeq := fun k ↦ r ^ (k : ℕ) * t k

/-- Pointwise evaluation of `scaleParam`. -/
@[simp, grind =]
lemma scaleParam_apply (r : ℂ) (t : ParamSeq) (k : ℕ+) : scaleParam r t k = r ^ (k : ℕ) * t k := by
  rfl

private noncomputable abbrev sfOf (n : ℕ) (f : TauCeti.stableSymmetricSubmodule ℂ n) :
    TauCeti.SymmetricFunction ℂ :=
  DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℂ k) n f

private lemma aeval_scale_of_isWeightedHomogeneous {n : ℕ} {p : MvPolynomial ℕ+ ℂ}
    (hp : p.IsWeightedHomogeneous PNat.val n) (r : ℂ) (u : ℕ+ → ℂ) :
    MvPolynomial.aeval (fun k : ℕ+ ↦ r ^ (k : ℕ) * u k) p = r ^ n * MvPolynomial.aeval u p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : Finsupp.weight PNat.val s = n := hp (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, show
    (s.prod fun k e ↦ (r ^ (k : ℕ) * u k) ^ e) = r ^ n * (s.prod fun k e ↦ u k ^ e) by
    rw [Finsupp.prod, Finsupp.prod]; simp_rw [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; congr 2
    rw [← hsn, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_comm]]
  ring

private lemma okounkovEval_scaleParam_of {n : ℕ} (f : TauCeti.stableSymmetricSubmodule ℂ n)
    (r : ℂ) (t : ParamSeq) :
    okounkovEval (scaleParam r t) (sfOf n f) = r ^ n * okounkovEval t (sfOf n f) := by
  rw [okounkovEval_def, okounkovEval_def, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, show (fun k : ℕ+ ↦ (k : ℂ) * scaleParam r t k) =
      fun k : ℕ+ ↦ r ^ (k : ℕ) * ((k : ℂ) * t k) by ext; simp [mul_left_comm]]
  exact aeval_scale_of_isWeightedHomogeneous
    (TauCeti.SymmetricFunction.isWeightedHomogeneous_psumAlgEquiv_symm_of ℂ f) r _

private lemma okounkovEval_zero_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    (f : TauCeti.stableSymmetricSubmodule ℂ n) : okounkovEval 0 (sfOf n f) = 0 := by
  rw [show (0 : ParamSeq) = scaleParam 0 0 by ext k; simp [zero_pow k.ne_zero],
    okounkovEval_scaleParam_of, zero_pow hn, zero_mul]

/-- Homogeneity of `schurSpec` under `scaleParam`: $s_\mu(r \cdot t) = r^{|\mu|} s_\mu(t)$. -/
theorem schurSpec_scaleParam (μ : YoungDiagram) (r : ℂ) (t : ParamSeq) :
    schurSpec μ (scaleParam r t) = r ^ μ.card * schurSpec μ t :=
  okounkovEval_scaleParam_of _ r t

/-- Homogeneity of `skewSchurSpec` under `scaleParam`:
$s_{\lambda \setminus \mu}(r \cdot t) = r^{|\lambda| - |\mu|} s_{\lambda \setminus \mu}(t)$. -/
theorem skewSchurSpec_scaleParam (μ lam : YoungDiagram) (r : ℂ) (t : ParamSeq) :
    skewSchurSpec μ lam (scaleParam r t) = r ^ (lam.card - μ.card) * skewSchurSpec μ lam t :=
  okounkovEval_scaleParam_of _ r t

/-- At the empty Young diagram, $s_\emptyset(t) = 1$. -/
@[simp, grind =]
theorem schurSpec_bot (t : ParamSeq) : schurSpec ⊥ t = 1 := by
  have hof : sfOf (⊥ : YoungDiagram).card (TauCeti.stableSchur ℂ (TauCeti.shapePartition ⊥)) = 1 :=
    TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
      rw [TauCeti.SymmetricFunction.specialization_of, map_one,
        TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_eq_rename,
        TauCeti.ofPartition_shapePartition, TauCeti.diagramSchurPoly_bot, map_one]
  rw [schurSpec_def]; exact (congrArg (okounkovEval t) hof).trans (map_one _)

private lemma card_ne_zero_of_ne_bot {μ : YoungDiagram} (h : μ ≠ ⊥) : μ.card ≠ 0 :=
  fun hc ↦ h (YoungDiagram.ext (by simpa using Finset.card_eq_zero.mp hc))

/-- At the zero parameter sequence, $s_\mu(0) = \delta_{\mu, \emptyset}$. -/
@[simp, grind =]
theorem schurSpec_zero (μ : YoungDiagram) : schurSpec μ 0 = if μ = ⊥ then 1 else 0 := by
  split_ifs with h
  · subst h; exact schurSpec_bot 0
  · exact okounkovEval_zero_of_ne_zero (card_ne_zero_of_ne_bot h) _

/-- Skew Schur specialization with empty inner shape recovers `schurSpec`. -/
@[simp, grind =]
theorem skewSchurSpec_bot (lam : YoungDiagram) (t : ParamSeq) :
    skewSchurSpec ⊥ lam t = schurSpec lam t := by
  rw [skewSchurSpec_def, schurSpec_def, TauCeti.SymmetricFunction.of_stableSkewSchur_bot]

/-- Skew Schur specialization at identical inner and outer diagrams equals `1`. -/
@[simp, grind =]
theorem skewSchurSpec_self (μ : YoungDiagram) (t : ParamSeq) : skewSchurSpec μ μ t = 1 := by
  rw [skewSchurSpec_def, TauCeti.SymmetricFunction.of_stableSkewSchur_self, map_one]

/-- When `¬ μ ≤ lam`, `skewSchurSpec μ lam t = 0`. -/
theorem skewSchurSpec_eq_zero_of_not_le {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) (t : ParamSeq) :
    skewSchurSpec μ lam t = 0 := by
  rw [skewSchurSpec_def, TauCeti.SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le h, map_zero]

/-- At the zero parameter sequence, $s_{\lambda \setminus \mu}(0) = \delta_{\mu, \lambda}$. -/
@[simp, grind =]
theorem skewSchurSpec_zero (μ lam : YoungDiagram) :
    skewSchurSpec μ lam 0 = if μ = lam then 1 else 0 := by
  split_ifs with h
  · subst h; exact skewSchurSpec_self μ 0
  · by_cases hle : μ ≤ lam
    · have hcard : μ.card < lam.card := Finset.card_lt_card
        (lt_of_le_of_ne (YoungDiagram.cells_subset_iff.mpr hle) fun hc ↦ h (YoungDiagram.ext hc))
      exact okounkovEval_zero_of_ne_zero (by omega) _
    · exact skewSchurSpec_eq_zero_of_not_le hle 0

/-! ### Newton's identity, Jacobi--Trudi, Skew Jacobi--Trudi, and Miwa specialization -/

private lemma derivative_mk_pow {A : Type*} [CommRing A] (x : A) :
    PowerSeries.derivative (PowerSeries.mk fun n ↦ x ^ n) =
      (PowerSeries.C x * PowerSeries.mk fun n ↦ x ^ n) * PowerSeries.mk fun n ↦ x ^ n := by
  set G : PowerSeries A := PowerSeries.mk fun n ↦ x ^ n
  set F : PowerSeries A := 1 - PowerSeries.C x * PowerSeries.X
  have hGF : G * F = 1 := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one x
  have hder : PowerSeries.derivative (G * F) = 0 := by rw [hGF, PowerSeries.derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show PowerSeries.derivative F = -PowerSeries.C x by simp [F, map_sub]] at hder
  have h1 : F * PowerSeries.derivative G = PowerSeries.C x * G := by linear_combination hder
  calc PowerSeries.derivative G = (G * F) * PowerSeries.derivative G := by rw [hGF, one_mul]
    _ = G * (F * PowerSeries.derivative G) := by ring
    _ = (PowerSeries.C x * G) * G := by rw [h1]; ring

private lemma mul_hsymm_succ_eq_sum_psum_mul_hsymm (d m : ℕ) :
    ((m + 1 : ℕ) : MvPolynomial (Fin d) ℂ) * MvPolynomial.hsymm (Fin d) ℂ (m + 1) =
      ∑ j ∈ Finset.range (m + 1),
        MvPolynomial.psum (Fin d) ℂ (j + 1) * MvPolynomial.hsymm (Fin d) ℂ (m - j) := by
  let A := MvPolynomial (Fin d) ℂ
  let G : Fin d → PowerSeries A := fun i ↦ PowerSeries.mk fun n ↦ (MvPolynomial.X i : A) ^ n
  have hprod : ∀ s : Finset (Fin d), PowerSeries.derivative (∏ i ∈ s, G i) =
      (∑ i ∈ s, PowerSeries.C (MvPolynomial.X i : A) * G i) * ∏ i ∈ s, G i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
        Finset.sum_insert ha, derivative_mk_pow]; ring
  have huniv := congrArg (PowerSeries.coeff m) (hprod Finset.univ)
  rw [← TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin d) ℂ, PowerSeries.coeff_derivative,
    PowerSeries.coeff_mk, mul_comm _ ((m : A) + 1), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦ PowerSeries.coeff j (∑ i : Fin d, PowerSeries.C (MvPolynomial.X i : A) * G i) *
        PowerSeries.coeff k (PowerSeries.mk fun n ↦ MvPolynomial.hsymm (Fin d) ℂ n))] at huniv
  rw [Nat.cast_add, Nat.cast_one, huniv]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mk]; congr 1; rw [map_sum, MvPolynomial.psum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ']

private lemma stableHsymm_succ_newton (m : ℕ) :
    ((m + 1 : ℕ) : TauCeti.SymmetricFunction ℂ) * sfOf (m + 1) (TauCeti.stableHsymm ℂ (m + 1)) =
      ∑ j ∈ Finset.range (m + 1),
        sfOf (j + 1) (TauCeti.stablePsum ℂ (Nat.succ_ne_zero j)) *
          sfOf (m - j) (TauCeti.stableHsymm ℂ (m - j)) :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    simp only [map_mul, map_natCast, map_sum, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableHsymm, TauCeti.coe_stableSymmetricProj_stablePsum]
    exact mul_hsymm_succ_eq_sum_psum_mul_hsymm d m

/-- Compatibility of `hsymmSpec` with `gammaCoeff`: for every $m \in \mathbb{N}$,
$h_m(t) = \gamma_m(t)$ matches the $z^m$-coefficient of $\gamma(z, t)$. -/
theorem hsymmSpec_natCast_eq_gammaCoeff (m : ℕ) (t : ParamSeq) :
    hsymmSpec (m : ℤ) t = gammaCoeff m t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [hsymmSpec_def]
    · have hnewt := congrArg (okounkovEval t) (stableHsymm_succ_newton m)
      simp only [map_mul, map_natCast, map_sum] at hnewt
      have hne : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      let hm1 := sfOf (m + 1) (TauCeti.stableHsymm ℂ (m + 1))
      rw [hsymmSpec_def, ite_eq_left (Int.natCast_nonneg (m + 1)), Int.toNat_natCast,
        gammaCoeff_succ, show okounkovEval t hm1 = ((m + 1 : ℂ))⁻¹ *
          (((m + 1 : ℕ) : ℂ) * okounkovEval t hm1) by
          push_cast; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul], hnewt]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
      have hh : okounkovEval t (sfOf (m - j) (TauCeti.stableHsymm ℂ (m - j))) =
          hsymmSpec ((m - j : ℕ) : ℤ) t := by
        rw [hsymmSpec_def, ite_eq_left (Int.natCast_nonneg (m - j)), Int.toNat_natCast]
      rw [show sfOf (j + 1) (TauCeti.stablePsum ℂ (Nat.succ_ne_zero j)) =
          sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero) from rfl,
        okounkovEval_stablePsum, hh, ih (m - j) (by omega)]
      simp [jp]

private noncomputable def stableHsymmInt (k : ℤ) : TauCeti.SymmetricFunction ℂ :=
  if 0 ≤ k then sfOf k.toNat (TauCeti.stableHsymm ℂ k.toNat) else 0

private lemma specialization_stableHsymmInt (d : ℕ) (k : ℤ) :
    TauCeti.SymmetricFunction.specialization ℂ d (stableHsymmInt k) =
      TauCeti.hsymmInt (Fin d) ℂ k := by
  rw [stableHsymmInt]; split_ifs with hk
  · rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableHsymm,
      TauCeti.hsymmInt_of_nonneg hk]
  · rw [map_zero, TauCeti.hsymmInt_of_neg (not_le.mp hk)]

private lemma of_stableSkewSchur_eq_det_stableHsymmInt {μ lam : YoungDiagram} {N : ℕ}
    (hle : μ ≤ lam) (hN : lam.colLen 0 ≤ N) :
    DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule ℂ n) (lam.card - μ.card)
        (TauCeti.stableSkewSchur ℂ μ lam) =
      (Matrix.of fun i j : Fin N ↦
        stableHsymmInt ((lam.rowLen i : ℤ) - (i : ℤ) - (μ.rowLen j : ℤ) + (j : ℤ))).det :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [TauCeti.SymmetricFunction.specialization_of_stableSkewSchur,
      TauCeti.skewSchurPoly_eq_det_hsymmInt_of_le d ℂ hle hN, AlgHom.map_det]
    congr 1; ext i j : 2
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      specialization_stableHsymmInt]
    congr 1; ring

/-- Skew Jacobi--Trudi determinantal formula for `skewSchurSpec`: for `μ ≤ lam` and
`N ≥ lam.colLen 0`, $s_{\lambda \setminus \mu}(t) = \det(h_{\lambda_i - i - \mu_j + j}(t))$. -/
theorem skewSchurSpec_eq_det_hsymmSpec {μ lam : YoungDiagram} {N : ℕ}
    (hle : μ ≤ lam) (hN : lam.colLen 0 ≤ N) (t : ParamSeq) :
    skewSchurSpec μ lam t = (Matrix.of fun i j : Fin N ↦
      hsymmSpec ((lam.rowLen i : ℤ) - (i : ℤ) - (μ.rowLen j : ℤ) + (j : ℤ)) t).det := by
  rw [skewSchurSpec_def, of_stableSkewSchur_eq_det_stableHsymmInt hle hN, AlgHom.map_det]
  congr 1; ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, stableHsymmInt,
    hsymmSpec_def]
  split_ifs <;> simp

/-- Jacobi--Trudi determinantal formula for `schurSpec`: for `N ≥ μ.colLen 0`,
$s_\mu(t) = \det(h_{\mu_i - i + j}(t))_{0 \le i, j < N}$. -/
theorem schurSpec_eq_det_hsymmSpec {μ : YoungDiagram} {N : ℕ}
    (hN : μ.colLen 0 ≤ N) (t : ParamSeq) :
    schurSpec μ t =
      (Matrix.of fun i j : Fin N ↦ hsymmSpec ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) t).det := by
  rw [← skewSchurSpec_bot, skewSchurSpec_eq_det_hsymmSpec bot_le hN]; congr 1; ext i j; simp

private lemma gammaCoeff_star (m : ℕ) (t : ParamSeq) :
    gammaCoeff m (fun k ↦ star (t k)) = star (gammaCoeff m t) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp
    · simp only [gammaCoeff_succ, RCLike.star_def, map_mul, map_inv₀, map_add, map_natCast,
        map_one, map_sum] at ih ⊢
      refine congrArg (((m : ℂ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [ih (m - j) (by omega)]

private lemma hsymmSpec_star (k : ℤ) (t : ParamSeq) :
    hsymmSpec k (fun k' ↦ star (t k')) = star (hsymmSpec k t) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hsymmSpec_natCast_eq_gammaCoeff, hsymmSpec_natCast_eq_gammaCoeff, gammaCoeff_star]
  · rw [hsymmSpec_of_neg (not_le.mp hk), hsymmSpec_of_neg (not_le.mp hk), star_zero]

/-- Complex-conjugation compatibility for `skewSchurSpec`:
$s_{\lambda \setminus \mu}(\overline{t}) = \overline{s_{\lambda \setminus \mu}(t)}$. -/
theorem skewSchurSpec_star (μ lam : YoungDiagram) (t : ParamSeq) :
    skewSchurSpec μ lam (fun k ↦ star (t k)) = star (skewSchurSpec μ lam t) := by
  by_cases hle : μ ≤ lam
  · rw [skewSchurSpec_eq_det_hsymmSpec hle le_rfl, skewSchurSpec_eq_det_hsymmSpec hle le_rfl,
      RCLike.star_def, RingHom.map_det (starRingEnd ℂ)]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← RCLike.star_def,
      hsymmSpec_star]
  · rw [skewSchurSpec_eq_zero_of_not_le hle, skewSchurSpec_eq_zero_of_not_le hle, star_zero]

/-- Complex-conjugation compatibility for `schurSpec`:
$s_\mu(\overline{t}) = \overline{s_\mu(t)}$. -/
theorem schurSpec_star (μ : YoungDiagram) (t : ParamSeq) :
    schurSpec μ (fun k ↦ star (t k)) = star (schurSpec μ t) := by
  rw [← skewSchurSpec_bot, ← skewSchurSpec_bot, skewSchurSpec_star]

private lemma gammaCoeff_shiftUnit (m : ℕ) (z : ℂ) : gammaCoeff m (shiftUnit z) = z ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp
    · rw [gammaCoeff_succ]
      have hterm : ∀ j ∈ Finset.range (m + 1), ((j + 1 : ℂ)) * shiftUnit z ⟨j + 1, Nat.succ_pos j⟩ *
          gammaCoeff (m - j) (shiftUnit z) = z ^ (m + 1) := fun j hj ↦ by
        let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
        have hj_ne : ((j + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        change ((j + 1 : ℂ)) * shiftUnit z jp * gammaCoeff (m - j) (shiftUnit z) = z ^ (m + 1)
        rw [shiftUnit_apply z jp, ih (m - j) (by omega), show (jp : ℂ) = (j + 1 : ℂ) by simp [jp],
          show (jp : ℕ) = j + 1 from rfl, mul_div_cancel₀ _ hj_ne, ← pow_add,
          show j + 1 + (m - j) = m + 1 by have := Finset.mem_range.mp hj; omega]
      have hm_ne : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]

private lemma okounkovEval_shiftUnit_eq_specialization_one (z : ℂ) :
    okounkovEval (shiftUnit z) =
      (MvPolynomial.aeval fun _ : Fin 1 ↦ z).comp (TauCeti.SymmetricFunction.specialization ℂ 1) :=
  TauCeti.SymmetricFunction.algHom_ext_psum fun k ↦ by
    rw [okounkovEval_stablePsum, shiftUnit_apply,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.ne_zero), AlgHom.comp_apply,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stablePsum,
      MvPolynomial.psum, map_sum]; simp

/-- Single-variable Miwa specialization: $s_\mu(\{z\}) = z^{|\mu|}$ if $\ell(\mu) \le 1$, and $0$
otherwise. -/
theorem schurSpec_shiftUnit (μ : YoungDiagram) (z : ℂ) :
    schurSpec μ (shiftUnit z) = if μ.colLen 0 ≤ 1 then z ^ μ.card else 0 := by
  split_ifs with hcol
  · rw [schurSpec_eq_det_hsymmSpec hcol, Matrix.det_fin_one, Matrix.of_apply,
      show (μ.rowLen (0 : Fin 1) : ℤ) - ((0 : Fin 1) : ℤ) + ((0 : Fin 1) : ℤ) = (μ.rowLen 0 : ℤ)
        by simp, hsymmSpec_natCast_eq_gammaCoeff, gammaCoeff_shiftUnit]
    have hcard := YoungDiagram.card_eq_sum_range_rowLen μ hcol
    rw [Finset.sum_range_one] at hcard; rw [hcard]
  · rw [schurSpec_def, okounkovEval_shiftUnit_eq_specialization_one, AlgHom.comp_apply,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.schurPoly_eq_rename, TauCeti.ofPartition_shapePartition,
      TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (by simpa using not_le.mp hcol), map_zero,
      map_zero]

/-- Elementary-Schur differential Taylor expansion under Miwa shift $x \mapsto x + \{z\}$: for any
symmetric function `f` of bounded degree `N`, evaluating at `x + shiftUnit z` expands in powers of
`z` via `plethysticExpCoeff ℂ (fun _ ↦ 1) n`, corresponding to
$\mathrm{p}_n(\partial_{x_1}, \partial_{x_2}/2, \dots)$. -/
theorem okounkovEval_add_shiftUnit {N : ℕ} (x : ParamSeq) (z : ℂ)
    (f : TauCeti.SymmetricFunction ℂ) (hf : ∀ n, N < n → f n = 0) :
    okounkovEval (x + shiftUnit z) f = ∑ n ∈ Finset.range (N + 1),
      okounkovEval x (TauCeti.SymmetricFunction.plethysticExpCoeff ℂ (fun _ ↦ 1) n f) * z ^ n := by
  have hhom : okounkovEval (x + shiftUnit z) =
      (Polynomial.aeval z).comp ((Polynomial.mapAlgHom (okounkovEval x)).comp
        (TauCeti.SymmetricFunction.plethysticShiftAlgHom ℂ fun _ ↦ (1 : ℂ))) :=
    TauCeti.SymmetricFunction.algHom_ext_psum fun k ↦ by
      have hk : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
      simp [Pi.add_apply, mul_add, shiftUnit_apply, mul_div_cancel₀ _ hk]
  rw [DFunLike.congr_fun hhom f, AlgHom.comp_apply, AlgHom.comp_apply,
    TauCeti.SymmetricFunction.plethysticShiftAlgHom_eq_plethysticExpPoly ℂ (fun _ ↦ (1 : ℂ)) hf,
    TauCeti.SymmetricFunction.plethysticExpPoly_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp

/-! ### 3. Partition generating-series summability -/

private lemma rowLens_count_eq_zero_of_gt {μ : YoungDiagram} {K r : ℕ}
    (hK : μ.rowLen 0 ≤ K) (hr : K < r) : (μ.rowLens : Multiset ℕ).count r = 0 := by
  refine Multiset.count_eq_zero_of_notMem fun hmem ↦ ?_
  rw [YoungDiagram.coe_rowLens, Multiset.mem_map] at hmem; obtain ⟨j, _, rfl⟩ := hmem
  exact absurd ((μ.rowLen_anti 0 j j.zero_le).trans hK) (not_le.mpr hr)

private lemma card_eq_sum_fin_count_rowLens {μ : YoungDiagram} {K : ℕ} (hK : μ.rowLen 0 ≤ K) :
    μ.card = ∑ i : Fin K, (μ.rowLens : Multiset ℕ).count ((i : ℕ) + 1) * ((i : ℕ) + 1) := by
  have hp : (TauCeti.shapePartition μ).parts = (μ.rowLens : Multiset ℕ) :=
    TauCeti.shapePartition_parts μ
  have hsum : μ.card = ∑ r ∈ (μ.rowLens : Multiset ℕ).toFinset,
      (μ.rowLens : Multiset ℕ).count r * r := by
    rw [← (TauCeti.shapePartition μ).parts_sum, hp, Finset.sum_multiset_count]
    simp_rw [smul_eq_mul]
  let emb : Fin K ↪ ℕ := ⟨fun i ↦ (i : ℕ) + 1, fun a b h ↦ Fin.ext (Nat.succ.inj h)⟩
  have hsub : (μ.rowLens : Multiset ℕ).toFinset ⊆ Finset.univ.map emb := fun r hr ↦ by
    rw [Multiset.mem_toFinset] at hr
    have hr_pos : 0 < r := (TauCeti.shapePartition μ).parts_pos (hp.symm ▸ hr)
    have hr_le : r ≤ K := by
      by_contra hgt
      exact (Multiset.count_pos.mpr hr).ne' (rowLens_count_eq_zero_of_gt hK (not_le.mp hgt))
    exact Finset.mem_map.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hr_pos⟩
  rw [hsum, Finset.sum_subset hsub (fun r _ hr ↦ by
    rw [Multiset.mem_toFinset] at hr; rw [Multiset.count_eq_zero.mpr hr, zero_mul]), Finset.sum_map]
  rfl

private lemma sum_range_pow_le_inv_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ c ∈ Finset.range n, x ^ c) ≤ (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hmul : (1 - x) * ∑ c ∈ Finset.range n, x ^ c = 1 - x ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle1 : (1 - x) * ∑ c ∈ Finset.range n, x ^ c ≤ 1 := by rw [hmul]; linarith [pow_nonneg hx0 n]
  exact ((inv_mul_cancel_left₀ h1x.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1x.le))).trans_eq (mul_one _)

/-- Summability of $q^{|\mu|}$ over all Young diagrams $\mu \in \mathbb{Y}$ for $0 \le q < 1$. -/
theorem summable_pow_card_youngDiagram {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun μ : YoungDiagram ↦ q ^ μ.card) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine summable_of_sum_le (fun μ ↦ pow_nonneg hq0 μ.card)
    (c := Real.exp ((1 - q)⁻¹ / (1 - q))) fun s ↦ ?_
  let K : ℕ := s.sup fun μ ↦ μ.rowLen 0
  let M : ℕ := s.sup fun μ ↦ μ.colLen 0
  let φ : {μ : YoungDiagram // μ ∈ s} → (Fin K → Fin (M + 1)) := fun μ i ↦
    ⟨(μ.1.rowLens : Multiset ℕ).count ((i : ℕ) + 1), by
      have h1 := Multiset.count_le_card ((i : ℕ) + 1) (μ.1.rowLens : Multiset ℕ)
      have h2 : (μ.1.rowLens : Multiset ℕ).card = μ.1.colLen 0 := by
        rw [Multiset.coe_card, YoungDiagram.length_rowLens]
      have h3 : μ.1.colLen 0 ≤ M := Finset.le_sup (f := fun ν : YoungDiagram ↦ ν.colLen 0) μ.2
      omega⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (YoungDiagram.rowLen_injective (funext fun j ↦ by
      have hms : (a.1.rowLens : Multiset ℕ) = (b.1.rowLens : Multiset ℕ) :=
        Multiset.ext.mpr fun r ↦ by
          rcases Nat.eq_zero_or_pos r with rfl | hr0
          · rw [← TauCeti.shapePartition_parts a.1, ← TauCeti.shapePartition_parts b.1,
              Multiset.count_eq_zero_of_notMem fun h ↦
                Nat.lt_irrefl 0 ((TauCeti.shapePartition a.1).parts_pos h),
              Multiset.count_eq_zero_of_notMem fun h ↦
                Nat.lt_irrefl 0 ((TauCeti.shapePartition b.1).parts_pos h)]
          · by_cases hrK : r ≤ K
            · simpa only [φ, Nat.sub_add_cancel hr0] using
                congrArg Fin.val (congrFun hab ⟨r - 1, by omega⟩)
            · rw [rowLens_count_eq_zero_of_gt (Finset.le_sup (f := fun ν ↦ ν.rowLen 0) a.2)
                (not_le.mp hrK), rowLens_count_eq_zero_of_gt
                (Finset.le_sup (f := fun ν ↦ ν.rowLen 0) b.2) (not_le.mp hrK)]
      have hlist : a.1.rowLens = b.1.rowLens := by
        rw [← YoungDiagram.sort_coe_rowLens a.1, ← YoungDiagram.sort_coe_rowLens b.1, hms]
      rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hlist]))
  let W : (Fin K → Fin (M + 1)) → ℝ := fun f ↦ ∏ i : Fin K, (q ^ ((i : ℕ) + 1)) ^ (f i : ℕ)
  have hsum_le : ∑ μ ∈ s, q ^ μ.card ≤ ∑ f : Fin K → Fin (M + 1), W f := by
    classical
    calc ∑ μ ∈ s, q ^ μ.card = ∑ x ∈ s.attach, W (φ x) := by
          rw [← Finset.sum_attach]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [card_eq_sum_fin_count_rowLens (Finset.le_sup (f := fun ν ↦ ν.rowLen 0) x.2)]
          dsimp only [W, φ]; simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      _ = ∑ f ∈ s.attach.image φ, W f := (Finset.sum_image hφ_inj.injOn).symm
      _ ≤ ∑ f : Fin K → Fin (M + 1), W f := Finset.sum_le_univ_sum_of_nonneg fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hq0 _) _
  have hgeom_factor : ∀ i : Fin K, (∑ c : Fin (M + 1), (q ^ ((i : ℕ) + 1)) ^ (c : ℕ)) ≤
      Real.exp (q ^ ((i : ℕ) + 1) / (1 - q)) := fun i ↦ by
    set x : ℝ := q ^ ((i : ℕ) + 1)
    have hx0 : 0 ≤ x := pow_nonneg hq0 _
    have hxq : x ≤ q := pow_le_of_le_one hq0 hq1.le (Nat.succ_ne_zero _)
    have h1x : 0 < 1 - x := by linarith
    have hsum_c : (∑ c : Fin (M + 1), x ^ (c : ℕ)) ≤ x / (1 - x) + 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun c ↦ x ^ c) (M + 1)]
      exact (sum_range_pow_le_inv_sub hx0 (lt_of_le_of_lt hxq hq1) (M + 1)).trans_eq
        (by rw [div_add_one h1x.ne', add_sub_cancel, one_div])
    have hdiv_le : x / (1 - x) ≤ x / (1 - q) := div_le_div_of_nonneg_left hx0 h1q (by linarith)
    exact (hsum_c.trans (by linarith)).trans (Real.add_one_le_exp _)
  calc ∑ μ ∈ s, q ^ μ.card
      ≤ ∏ i : Fin K, ∑ c : Fin (M + 1), (q ^ ((i : ℕ) + 1)) ^ (c : ℕ) :=
        hsum_le.trans_eq (Fintype.prod_sum fun (i : Fin K) (c : Fin (M + 1)) ↦
          (q ^ ((i : ℕ) + 1)) ^ (c : ℕ)).symm
    _ ≤ ∏ i : Fin K, Real.exp (q ^ ((i : ℕ) + 1) / (1 - q)) := by
        gcongr with i _; exact hgeom_factor i
    _ = Real.exp (∑ i : Fin K, q ^ ((i : ℕ) + 1) / (1 - q)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((1 - q)⁻¹ / (1 - q)) := Real.exp_le_exp.mpr <| by
        rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k ↦ q ^ (k + 1)) K]
        refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun k _ ↦ ?_).trans
          (sum_range_pow_le_inv_sub hq0 hq1 K)) h1q.le
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 k) hq1.le

/-! ### 4. Analytic Cauchy and skew Cauchy identities -/

private noncomputable abbrev sfSchur (μ : YoungDiagram) : TauCeti.SymmetricFunction ℂ :=
  sfOf μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [RCLike.star_def, RCLike.mul_conj]

private noncomputable def shiftEvalHom (t : ParamSeq) :
    TauCeti.SymmetricFunction ℂ →ₐ[ℂ] TauCeti.SymmetricFunction ℂ :=
  ((Polynomial.aeval (R := TauCeti.SymmetricFunction ℂ)
    (1 : TauCeti.SymmetricFunction ℂ)).restrictScalars ℂ).comp
    (TauCeti.SymmetricFunction.plethysticShiftAlgHom ℂ fun k ↦ (k : ℂ) * t k)

private lemma shiftEvalHom_eq_comul (t : ParamSeq) :
    shiftEvalHom t = (Algebra.TensorProduct.productMap (AlgHom.id ℂ _)
      ((Algebra.ofId ℂ (TauCeti.SymmetricFunction ℂ)).comp (okounkovEval t))).comp
      (Bialgebra.comulAlgHom ℂ (TauCeti.SymmetricFunction ℂ)) :=
  TauCeti.SymmetricFunction.algHom_ext_psum fun _ ↦ by
    simp [shiftEvalHom, Algebra.algebraMap_eq_smul_one]

private lemma shiftEvalHom_stableSchur (μ : YoungDiagram) (t : ParamSeq) :
    shiftEvalHom t (sfSchur μ) = ∑ κ ∈ μ.subdiagrams, skewSchurSpec κ μ t • sfSchur κ := by
  rw [shiftEvalHom_eq_comul, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, ← skewSchurSpec_def, mul_smul_comm, mul_one]

private noncomputable def scaledPsumHom (t : ParamSeq) :
    TauCeti.SymmetricFunction ℂ →ₐ[ℂ] TauCeti.SymmetricFunction ℂ :=
  (MvPolynomial.aeval fun k : ℕ+ ↦ ((k : ℂ) * t k) • sfOf (k : ℕ) (TauCeti.stablePsum ℂ k.ne_zero))
    |>.comp (TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm.toAlgHom

private noncomputable def cauchyGen (t : ParamSeq) (m : ℕ) : TauCeti.SymmetricFunction ℂ :=
  scaledPsumHom t (sfOf m (TauCeti.stableHsymm ℂ m))

private lemma cauchyGen_zero (t : ParamSeq) : cauchyGen t 0 = 1 := by
  have h0 : sfOf 0 (TauCeti.stableHsymm ℂ 0) = 1 :=
    TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
      rw [TauCeti.SymmetricFunction.specialization_of, map_one,
        TauCeti.coe_stableSymmetricProj_stableHsymm, MvPolynomial.hsymm_zero]
  rw [cauchyGen, h0, map_one]

private lemma cauchyGen_succ (t : ParamSeq) (m : ℕ) :
    cauchyGen t (m + 1) = ((m + 1 : ℂ))⁻¹ • ∑ j ∈ Finset.range (m + 1),
      (((j + 1 : ℂ) * t (⟨j + 1, Nat.succ_pos j⟩ : ℕ+)) •
        sfOf (j + 1) (TauCeti.stablePsum ℂ (Nat.succ_ne_zero j))) * cauchyGen t (m - j) := by
  have hnewt := congrArg (scaledPsumHom t) (stableHsymm_succ_newton m)
  simp only [map_mul, map_natCast, map_sum] at hnewt
  have hne : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hstep : cauchyGen t (m + 1) =
      ((m + 1 : ℂ))⁻¹ • (((m + 1 : ℕ) : TauCeti.SymmetricFunction ℂ) * cauchyGen t (m + 1)) := by
    rw [show ((m + 1 : ℕ) : TauCeti.SymmetricFunction ℂ) * cauchyGen t (m + 1) =
      ((m + 1 : ℂ)) • cauchyGen t (m + 1) by rw [Algebra.smul_def]; push_cast; rfl,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hstep, cauchyGen, hnewt]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
  have hmap : scaledPsumHom t (sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero)) =
      ((jp : ℂ) * t jp) • sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero) := by
    simp [scaledPsumHom, sfOf]
  rw [show sfOf (j + 1) (TauCeti.stablePsum ℂ (Nat.succ_ne_zero j)) =
      sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero) from rfl, hmap,
    show (jp : ℂ) = (j + 1 : ℂ) by simp [jp]]
  rfl

private lemma cauchyGen_mem_lof_range (t : ParamSeq) (m : ℕ) :
    cauchyGen t m ∈ LinearMap.range
      (DirectSum.lof ℂ ℕ (fun n ↦ TauCeti.stableSymmetricSubmodule ℂ n) m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [cauchyGen_zero]
      exact ⟨TauCeti.stableSymmetricOne ℂ, TauCeti.SymmetricFunction.of_stableSymmetricOne⟩
    · rw [cauchyGen_succ]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
      obtain ⟨x, hx⟩ := ih (m - j) (by omega)
      rw [show m + 1 = j + 1 + (m - j) by have := Finset.mem_range.mp hj; omega, ← hx,
        DirectSum.lof_eq_of, sfOf, ← DirectSum.of_smul, DirectSum.of_mul_of]
      exact ⟨_, rfl⟩

private lemma cauchyGen_mul_of_component_ne (t : ParamSeq) (m : ℕ) {k n : ℕ}
    (z : TauCeti.stableSymmetricSubmodule ℂ k) (hne : n ≠ m + k) :
    (cauchyGen t m * sfOf k z) n = 0 := by
  obtain ⟨x, hx⟩ := cauchyGen_mem_lof_range t m
  rw [← hx, DirectSum.lof_eq_of, sfOf, DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ hne]

private lemma shiftEvalHom_cauchyGen (t t' : ParamSeq) (m : ℕ) :
    shiftEvalHom t' (cauchyGen t m) = ∑ r ∈ Finset.range (m + 1),
      gammaCoeff r (fun k ↦ (k : ℂ) * t k * t' k) • cauchyGen t (m - r) := by
  let s : ParamSeq := fun k ↦ (k : ℂ) * t k * t' k
  have hcomp : (shiftEvalHom t').comp (scaledPsumHom t) =
      (Algebra.TensorProduct.productMap (scaledPsumHom t)
        ((Algebra.ofId ℂ (TauCeti.SymmetricFunction ℂ)).comp (okounkovEval s))).comp
        (Bialgebra.comulAlgHom ℂ (TauCeti.SymmetricFunction ℂ)) :=
    TauCeti.SymmetricFunction.algHom_ext_psum fun _ ↦ by
      simp [shiftEvalHom, scaledPsumHom, sfOf, Algebra.smul_def, s]; ring
  have heval := DFunLike.congr_fun hcomp (sfOf m (TauCeti.stableHsymm ℂ m))
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, sfOf,
    TauCeti.SymmetricFunction.comul_of_stableHsymm, map_sum,
    Algebra.TensorProduct.productMap_apply_tmul, Algebra.ofId_apply] at heval
  change shiftEvalHom t' (cauchyGen t m) = _ at heval
  rw [heval, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun q r ↦ scaledPsumHom t (DirectSum.of _ q (TauCeti.stableHsymm ℂ q)) *
      (algebraMap ℂ (TauCeti.SymmetricFunction ℂ))
        (okounkovEval s (DirectSum.of _ r (TauCeti.stableHsymm ℂ r)))), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Nat.succ_sub_one, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
    show okounkovEval s (DirectSum.of _ r (TauCeti.stableHsymm ℂ r)) = gammaCoeff r s by
      rw [← hsymmSpec_natCast_eq_gammaCoeff, hsymmSpec_def, ite_eq_left (Int.natCast_nonneg r),
        Int.toNat_natCast], Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; rfl

private lemma hallInner_plethysticExpCoeff_eq (t : ParamSeq) (d : ℕ)
    (f g : TauCeti.SymmetricFunction ℂ) :
    TauCeti.SymmetricFunction.hallInner ℂ f
        (TauCeti.SymmetricFunction.plethysticExpCoeff ℂ (fun k ↦ (k : ℂ) * t k) d g) =
      TauCeti.SymmetricFunction.hallInner ℂ (cauchyGen t d * f) g := by
  let c : ℕ+ → ℂ := fun k ↦ (k : ℂ) * t k
  induction d using Nat.strong_induction_on generalizing f g with
  | _ d ih =>
    rcases d with _ | d
    · simp [cauchyGen_zero]
    · rw [TauCeti.SymmetricFunction.plethysticExpCoeff_succ, cauchyGen_succ, smul_mul_assoc,
        Finset.sum_mul]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, map_smul, map_sum]
      rw [show algebraMap ℚ ℂ ((d + 1 : ℕ) : ℚ)⁻¹ = ((d + 1 : ℂ))⁻¹ by simp]; congr 1
      have hIcc : Finset.Icc 1 (d + 1) =
          (Finset.range (d + 1)).map ⟨fun j ↦ j + 1, add_left_injective 1⟩ := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
      change (TauCeti.SymmetricFunction.hallInner ℂ f)
          (TauCeti.SymmetricFunction.psumShiftDerivSeq ℂ c (jp : ℕ)
            (TauCeti.SymmetricFunction.plethysticExpCoeff ℂ c (d + 1 - (j + 1)) g)) = _
      rw [Nat.succ_sub_succ_eq_sub d j, TauCeti.SymmetricFunction.psumShiftDerivSeq_pnat,
        LinearMap.smul_apply, map_smul, ← TauCeti.SymmetricFunction.hallInner_psumMulOp,
        TauCeti.SymmetricFunction.psumMulOp_apply, ih (d - j) (by omega),
        show sfOf (j + 1) (TauCeti.stablePsum ℂ (Nat.succ_ne_zero j)) =
          sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero) from rfl,
        show cauchyGen t (d - j) * (sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero) * f) =
          (sfOf (jp : ℕ) (TauCeti.stablePsum ℂ jp.ne_zero) * cauchyGen t (d - j)) * f by ring,
        smul_mul_assoc, smul_mul_assoc, map_smul]
      simp [c, jp]

private lemma hallInner_shiftEvalHom {N : ℕ} (t : ParamSeq)
    (f g : TauCeti.SymmetricFunction ℂ) (hg : ∀ n, N < n → g n = 0) :
    TauCeti.SymmetricFunction.hallInner ℂ f (shiftEvalHom t g) =
      ∑ d ∈ Finset.range (N + 1), TauCeti.SymmetricFunction.hallInner ℂ (cauchyGen t d * f) g := by
  rw [shiftEvalHom, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    TauCeti.SymmetricFunction.plethysticShiftAlgHom_eq_plethysticExpPoly ℂ _ hg,
    TauCeti.SymmetricFunction.plethysticExpPoly_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [hallInner_plethysticExpCoeff_eq]

private lemma hallInner_stableSchur_shapePartition (μ κ : YoungDiagram) :
    TauCeti.SymmetricFunction.hallInner ℂ (sfSchur μ) (sfSchur κ) = if μ = κ then 1 else 0 := by
  by_cases h : μ = κ
  · subst h; rw [ite_eq_left rfl, TauCeti.SymmetricFunction.hallInner_of_same,
      TauCeti.stableHallInner_stableSchur, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases hc : μ.card = κ.card
    · let p : μ.card.Partition := κ.toPartition hc.symm
      have hof : sfSchur κ = sfOf μ.card (TauCeti.stableSchur ℂ p) :=
        TauCeti.SymmetricFunction.ext_specialization fun _ ↦ by
          simp [sfSchur, sfOf, p, TauCeti.schurPoly_eq_rename]
      have hne : TauCeti.shapePartition μ ≠ p := fun hp ↦ h <| by
        have := congrArg YoungDiagram.ofPartition hp; simpa [p] using this
      rw [hof, TauCeti.SymmetricFunction.hallInner_of_same, TauCeti.stableHallInner_stableSchur,
        ite_eq_right hne]
    · exact TauCeti.SymmetricFunction.hallInner_of_ne hc _ _

private lemma hallInner_cauchyGen_mul_stableSchur (μ outer : YoungDiagram) (t : ParamSeq) :
    TauCeti.SymmetricFunction.hallInner ℂ
        (cauchyGen t (outer.card - μ.card) * sfSchur μ) (sfSchur outer) =
      skewSchurSpec μ outer t := by
  by_cases hcard : μ.card ≤ outer.card
  · have hlhs := hallInner_shiftEvalHom t (sfSchur μ) (sfSchur outer) fun n hn ↦
      DirectSum.of_eq_of_ne _ _ _ (Nat.ne_of_gt hn)
    have hcollapse : (∑ d ∈ Finset.range (outer.card + 1),
        TauCeti.SymmetricFunction.hallInner ℂ (cauchyGen t d * sfSchur μ) (sfSchur outer)) =
          TauCeti.SymmetricFunction.hallInner ℂ
            (cauchyGen t (outer.card - μ.card) * sfSchur μ) (sfSchur outer) := by
      rw [Finset.sum_eq_single (outer.card - μ.card)]
      · intro d _ hne; rw [TauCeti.SymmetricFunction.hallInner_of_right,
          cauchyGen_mul_of_component_ne t d _ (by omega), map_zero, LinearMap.zero_apply]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [← hcollapse, ← hlhs, shiftEvalHom_stableSchur, map_sum]
    simp_rw [map_smul, hallInner_stableSchur_shapePartition, smul_eq_mul]
    by_cases hle : μ ≤ outer
    · rw [Finset.sum_eq_single μ]
      · simp
      · exact fun κ _ hκ ↦ by rw [ite_eq_right hκ.symm, mul_zero]
      · exact fun hnot ↦ absurd (YoungDiagram.mem_subdiagrams.mpr hle) hnot
    · rw [skewSchurSpec_eq_zero_of_not_le hle]
      exact Finset.sum_eq_zero fun κ hκ ↦ by
        rw [ite_eq_right (fun h : μ = κ ↦ hle (h ▸ YoungDiagram.mem_subdiagrams.mp hκ)), mul_zero]
  · rw [skewSchurSpec_eq_zero_of_not_le (fun hle ↦
      hcard (Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle))),
      Nat.sub_eq_zero_of_le (le_of_not_ge hcard), TauCeti.SymmetricFunction.hallInner_of_right,
      cauchyGen_mul_of_component_ne t 0 (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))
        (by omega), map_zero, LinearMap.zero_apply]

/-- Homogeneous skew Cauchy identity at outer size `N`:
$\sum_{\lambda \vdash N} s_{\lambda \setminus \mu}(t) s_{\lambda \setminus \mu}(t')$ expands over
inner subdiagrams $\kappa \subseteq \mu$ weighted by $\gamma_r((k t_k t'_k)_k)$. -/
theorem sum_skewSchurSpec_mul_eq (N : ℕ) (μ : YoungDiagram) (t t' : ParamSeq) :
    (∑ lam : N.Partition, skewSchurSpec μ (YoungDiagram.ofPartition lam) t *
        skewSchurSpec μ (YoungDiagram.ofPartition lam) t') =
      if μ.card ≤ N then ∑ r ∈ Finset.range (N - μ.card + 1),
        gammaCoeff r (fun k ↦ (k : ℂ) * t k * t' k) *
          ∑ κ ∈ μ.subdiagrams with μ.card - κ.card = N - μ.card - r,
            skewSchurSpec κ μ t * skewSchurSpec κ μ t'
      else 0 := by
  split_ifs with hcard
  · let m : ℕ := N - μ.card
    have hmN : m + μ.card = N := Nat.sub_add_cancel hcard
    have hterm : ∀ (s : ParamSeq) (lam : N.Partition),
        skewSchurSpec μ (YoungDiagram.ofPartition lam) s =
          (TauCeti.stableSchurBasis ℂ N).repr ((cauchyGen s m * sfSchur μ) N) lam := fun s lam ↦ by
      have hof : sfSchur (YoungDiagram.ofPartition lam) = sfOf N (TauCeti.stableSchur ℂ lam) :=
        TauCeti.SymmetricFunction.ext_specialization fun _ ↦ by
          simp [sfSchur, sfOf, TauCeti.schurPoly_eq_rename]
      have hh := hallInner_cauchyGen_mul_stableSchur μ (YoungDiagram.ofPartition lam) s
      rw [hof, YoungDiagram.card_ofPartition, TauCeti.SymmetricFunction.hallInner_of_right,
        TauCeti.stableHallInner_stableSchur_right] at hh
      exact hh.symm
    simp_rw [hterm t, hterm t', ← TauCeti.stableHallInner_apply]
    obtain ⟨xt', hxt'⟩ := cauchyGen_mem_lof_range t' m
    obtain ⟨yt', hyt'⟩ : cauchyGen t' m * sfSchur μ ∈ LinearMap.range (DirectSum.lof ℂ ℕ _ N) := by
      rw [← hmN, ← hxt', DirectSum.lof_eq_of, sfSchur, sfOf, DirectSum.of_mul_of]; exact ⟨_, rfl⟩
    rw [DirectSum.lof_eq_of] at hyt'
    have hinner1 : TauCeti.stableHallInner ℂ N ((cauchyGen t m * sfSchur μ) N)
        ((cauchyGen t' m * sfSchur μ) N) = TauCeti.SymmetricFunction.hallInner ℂ
          (cauchyGen t m * sfSchur μ) (cauchyGen t' m * sfSchur μ) := by
      rw [← hyt', TauCeti.SymmetricFunction.hallInner_of_right, DirectSum.of_eq_same]
    have hinner2 : TauCeti.SymmetricFunction.hallInner ℂ
        (cauchyGen t m * sfSchur μ) (cauchyGen t' m * sfSchur μ) =
        TauCeti.SymmetricFunction.hallInner ℂ (sfSchur μ)
          (shiftEvalHom t (cauchyGen t' m * sfSchur μ)) := by
      rw [hallInner_shiftEvalHom (N := N) t _ _ (fun n hn ↦
        cauchyGen_mul_of_component_ne t' m (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))
          (by dsimp [m]; omega)), Finset.sum_eq_single m]
      · intro d _ hdm; rw [← hyt', TauCeti.SymmetricFunction.hallInner_of_right,
          cauchyGen_mul_of_component_ne t d (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))
            (by dsimp [m] at hdm; omega), map_zero, LinearMap.zero_apply]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by dsimp [m]; omega)) hnot
    rw [hinner1, hinner2, map_mul, shiftEvalHom_cauchyGen t' t m, shiftEvalHom_stableSchur,
      Finset.sum_mul, map_sum,
      show (fun k : ℕ+ ↦ (k : ℂ) * t' k * t k) = fun k : ℕ+ ↦ (k : ℂ) * t k * t' k by ext; ring]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    have hκ_le : κ.card ≤ μ.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hκ))
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
    split_ifs with hdeg
    · rw [← hdeg, TauCeti.SymmetricFunction.hallInner_comm, hallInner_cauchyGen_mul_stableSchur]
      ring
    · rw [TauCeti.SymmetricFunction.hallInner_of_left,
        cauchyGen_mul_of_component_ne t' (m - r) (TauCeti.stableSchur ℂ (TauCeti.shapePartition κ))
          (by dsimp [m] at hdeg hrm ⊢; omega), map_zero, mul_zero]
  · exact Finset.sum_eq_zero fun lam _ ↦ by
      rw [skewSchurSpec_eq_zero_of_not_le (fun hle ↦
        hcard (by simpa using Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle))),
        zero_mul]

/-- Homogeneous Cauchy identity at degree `N`:
$\sum_{\lambda \vdash N} s_\lambda(t) s_\lambda(t') = \gamma_N((k t_k t'_k)_k)$. -/
theorem sum_schurSpec_mul_eq_gammaCoeff (N : ℕ) (t t' : ParamSeq) :
    (∑ lam : N.Partition, schurSpec (YoungDiagram.ofPartition lam) t *
        schurSpec (YoungDiagram.ofPartition lam) t') =
      gammaCoeff N (fun k ↦ (k : ℂ) * t k * t' k) := by
  simp_rw [← skewSchurSpec_bot]; rw [sum_skewSchurSpec_mul_eq N ⊥ t t']
  simp only [show (⊥ : YoungDiagram).card = 0 from rfl, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    YoungDiagram.subdiagrams_bot]
  rw [Finset.sum_eq_single N]
  · simp
  · intro r hr hne; have := Finset.mem_range.mp hr; simp [show 0 ≠ N - r by omega]
  · simp

end Papers.arxiv_2403_18141

