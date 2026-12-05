module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.AlickiFODC
public import Papers.arxiv_2401_05179.QMS.Dephasing
public import Papers.arxiv_2401_05179.QMS.IntertwiningCriterion

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Intertwining Curvature for Generators with Commuting Jump Operators

Formalizes Section 3.2 (lines 1243–1366) of Münch, Wirth, and Zhang (`arXiv:2401.05179v1`).

## Main declarations

- `QuantumMarkovSemigroup.alicki_set_eq_counterexample`: $M_2(\mathbb{C})$ counterexample
  showing $\{v_j\} = \{v_j^*\}$ without an involution fails $\sigma$-GNS symmetry.
- `QuantumMarkovSemigroup.alickiInvOfRangeEq`, `QuantumMarkovSemigroup.alickiInvOfRangeEq_apply`,
  `QuantumMarkovSemigroup.alickiInvOfRangeEq_involutive`: canonical involutive pairing
  constructed from `Set.range v = Set.range (fun j ↦ (v j)ᴴ)` and injectivity of `v`.
- `QuantumMarkovSemigroup.commute_conjTranspose_of_alicki`,
  `QuantumMarkovSemigroup.alickiGenerator_comp_commute`,
  `QuantumMarkovSemigroup.sum_alickiGenerator_isQMSGenerator`,
  `QuantumMarkovSemigroup.sum_alickiGenerator_isGNSSymmetric`,
  `QuantumMarkovSemigroup.sum_alickiGenerator_hasIntertwiningCurvature`, and the repaired
  `*_of_range_eq` counterparts (`thm:intertwining_QMS_very_commuting`).
- `QuantumMarkovSemigroup.commutingProjections_isQMSGenerator`,
  `QuantumMarkovSemigroup.commutingProjections_isTraciallySymmetric`,
  `QuantumMarkovSemigroup.commutingProjections_hasIntertwiningCurvature`,
  `QuantumMarkovSemigroup.projCondExp_isConditionalExpectation`,
  `QuantumMarkovSemigroup.projCondExp_pimsnerPopa_nonoptimal`, and
  `QuantumMarkovSemigroup.commutingProjections_and_veryCommuting_nonvacuous`.

## Formalization notes

* `Draft_2024_01_09_f.tex`, `thm:intertwining_QMS_very_commuting` (lines 1246–1256,
  `arXiv:2401.05179v1`): the source theorem assumes only the set equality
  $\{v_{j,k} \mid 1 \le j \le d_k\} = \{v_{j,k}^* \mid 1 \le j \le d_k\}$, which allows duplicate
  asymmetric jump operators with unequal multiplicities to break $\sigma$-GNS symmetry (witnessed
  by `alicki_set_eq_counterexample`). The sharp repair adds `Function.Injective (v k)` and
  nonvanishing `∀ k j, v k j ≠ 0` alongside `Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ)`
  (via `alickiInvOfRangeEq` and `alicki_omega_neg_of_mod`) in
  `sum_alickiGenerator_isQMSGenerator_of_range_eq`,
  `sum_alickiGenerator_isGNSSymmetric_of_range_eq`, and
  `sum_alickiGenerator_hasIntertwiningCurvature_of_range_eq`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179.QuantumMarkovSemigroup

/-- Concrete $M_2(\mathbb{C})$ counterexample showing $\{v_0, v_1, v_2\} = \{v_0^*, v_1^*, v_2^*\}$
without an involution pairing `inv : Equiv.Perm (Fin d)` fails GNS symmetry. -/
theorem alicki_set_eq_counterexample :
    ∃ (v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin 3 → ℝ),
      ({v 0, v 1, v 2} : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {(v 0)ᴴ, (v 1)ᴴ, (v 2)ᴴ} ∧
      Set.range v = Set.range (fun j ↦ (v j)ᴴ) ∧
      (∀ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) * v j * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        ((Real.exp (-ω j) : ℝ) : ℂ) • v j) ∧
      ¬ IsGNSSymmetric (1 : Matrix (Fin 2) (Fin 2) ℂ) (alickiGenerator v ω) := by
  let v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.single 0 1 1, Matrix.single 0 1 1, Matrix.single 1 0 1]
  have hv0 : (v 0)ᴴ = v 2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [v]
  have hv2 : (v 2)ᴴ = v 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [v]
  refine ⟨v, 0, ?_, ?_, fun _ ↦ by simp, fun hsym ↦ ?_⟩
  · ext M; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, show v 1 = v 0 from rfl, hv0, hv2]
    tauto
  · ext M; constructor <;> rintro ⟨j, rfl⟩ <;> fin_cases j <;>
      first | exact ⟨2, hv2⟩ | exact ⟨0, hv0⟩ | exact ⟨2, hv0.symm⟩ | exact ⟨0, hv2.symm⟩
  · have heq := normTrace_mul_gnsAdjoint_mul Matrix.PosDef.one (alickiGenerator v 0)
      (Matrix.single 0 1 1) (Matrix.single 1 0 1)
    rw [(isGNSSymmetric_iff_gnsAdjoint_eq Matrix.PosDef.one _).mp hsym] at heq
    have hl : normTrace (alickiGenerator v 0 (Matrix.single 0 1 1) * Matrix.single 1 0 1 * 1) = 1 :=
      by simp [v, alickiGenerator_apply, Fin.sum_univ_three, Fin.sum_univ_two, normTrace_def,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]; norm_num
    have hr : normTrace (Matrix.single 0 1 1 * alickiGenerator v 0 (Matrix.single 1 0 1) * 1) = 2 :=
      by simp [v, alickiGenerator_apply, Fin.sum_univ_three, Fin.sum_univ_two, normTrace_def,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]; norm_num
    rw [hr, hl] at heq; norm_num at heq

/-- Canonical involutive permutation on `Fin d` pairing each jump operator `v j` with its
adjoint `v (inv j) = (v j)ᴴ` when `v` is injective and `Set.range v = Set.range (fun j ↦ (v j)ᴴ)`.
-/
noncomputable def alickiInvOfRangeEq {ι : Type*} {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_inj : Function.Injective v)
    (hv_range : Set.range v = Set.range (fun j ↦ (v j)ᴴ)) :
    Equiv.Perm (Fin d) :=
  let hex : ∀ j : Fin d, ∃ j' : Fin d, v j' = (v j)ᴴ := fun j ↦ by
    have hm : (v j)ᴴ ∈ Set.range v := by rw [hv_range]; exact ⟨j, rfl⟩
    exact hm
  let f : Fin d → Fin d := fun j ↦ Classical.choose (hex j)
  have hf_spec : ∀ j, v (f j) = (v j)ᴴ := fun j ↦ Classical.choose_spec (hex j)
  have hff : ∀ j, f (f j) = j := fun j ↦
    hv_inj (by rw [hf_spec (f j), hf_spec j, Matrix.conjTranspose_conjTranspose])
  ⟨f, f, hff, hff⟩

lemma alickiInvOfRangeEq_apply {ι : Type*} {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_inj : Function.Injective v)
    (hv_range : Set.range v = Set.range (fun j ↦ (v j)ᴴ)) (j : Fin d) :
    v (alickiInvOfRangeEq v hv_inj hv_range j) = (v j)ᴴ :=
  Classical.choose_spec (show ∃ j' : Fin d, v j' = (v j)ᴴ from by
    have hm : (v j)ᴴ ∈ Set.range v := by rw [hv_range]; exact ⟨j, rfl⟩
    exact hm)

lemma alickiInvOfRangeEq_involutive {ι : Type*} {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_inj : Function.Injective v)
    (hv_range : Set.range v = Set.range (fun j ↦ (v j)ᴴ)) (j : Fin d) :
    alickiInvOfRangeEq v hv_inj hv_range (alickiInvOfRangeEq v hv_inj hv_range j) = j :=
  hv_inj (by
    rw [alickiInvOfRangeEq_apply v hv_inj hv_range,
      alickiInvOfRangeEq_apply v hv_inj hv_range, Matrix.conjTranspose_conjTranspose])

section Main
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

private lemma fodcIso_symm_apply {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (D : FirstOrderDiffCalc hσ L)
    (D' : FirstOrderDiffCalc hσ L) (ξ : D.F) : fodcIso D' D (fodcIso D D' ξ) = ξ := by
  have hcomp : (fodcIso D' D).comp (fodcIso D D') = LinearMap.id := by
    rw [fodcIso_eq_of_rightAct_partialMap D D ((fodcIso D' D).comp (fodcIso D D'))
      (fun η B ↦ by simp [fodcIso_rightAct]) (fun A ↦ by simp [fodcIso_partialMap])]
    exact (fodcIso_eq_of_rightAct_partialMap D D LinearMap.id (fun _ _ ↦ rfl) fun _ ↦ rfl).symm
  exact LinearMap.congr_fun hcomp ξ

private lemma hasIntertwiningCurvature_of_eq {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {L₁ L₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : L₁ = L₂)
    (C : FirstOrderDiffCalc hσ L₁) (C' : FirstOrderDiffCalc hσ L₂) {K : ℝ}
    (hK : HasIntertwiningCurvature C K) : HasIntertwiningCurvature C' K := by
  subst hL; let Φ := fodcIso C C'; let Ψ := fodcIso C' C
  obtain ⟨Pvec, hP0, hadd, hcont, hinter, hJ, hV, hcurv⟩ := hK
  let Φg := ((toGNSBimodule C'.F hσ).toLinearMap.comp
    (Φ.comp (toGNSBimodule C.F hσ).symm.toLinearMap)).toContinuousLinearMap
  refine ⟨fun t ↦ Φ.comp ((Pvec t).comp Ψ), LinearMap.ext fun ξ ↦ by
      simpa [Φ, Ψ, hP0] using fodcIso_symm_apply C' C ξ,
    fun s t hs ht ↦ LinearMap.ext fun ξ ↦ by
      simp only [Φ, Ψ, LinearMap.comp_apply, hadd s t hs ht]; rw [fodcIso_symm_apply C C'],
    fun ξ ↦ Φg.continuous.comp_continuousOn (hcont (Ψ ξ)), fun t A ht ↦ by
      dsimp [Φ, Ψ]; rw [fodcIso_partialMap, hinter t A ht, fodcIso_partialMap],
    fun t ξ ht ↦ by dsimp [Φ, Ψ]; rw [← fodcIso_J C C', hJ t _ ht, ← fodcIso_J C' C],
    fun s t ξ ht ↦ by dsimp [Φ, Ψ]; rw [fodcIso_V C' C, hV s t _ ht, fodcIso_V C C'],
    fun t ξ ht ↦ by simpa [Φ, Ψ, fodcIso_modInner] using hcurv t (Ψ ξ) ht⟩

private lemma hasIntertwiningCurvature_mono {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L)
    (C : FirstOrderDiffCalc hσ L) {K₁ K₂ : ℝ} (hK : HasIntertwiningCurvature C K₂)
    (hle : K₁ ≤ K₂) : HasIntertwiningCurvature C K₁ := by
  obtain ⟨Pvec, hP0, hadd, hcont, hinter, hJ, hV, hcurv⟩ := hK
  refine ⟨Pvec, hP0, hadd, hcont, hinter, hJ, hV, fun t ξ ht ↦ ?_⟩
  let r : ℝ := Real.exp (-2 * K₁ * t) - Real.exp (-2 * K₂ * t)
  let M := semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ)
  let N := HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)
  have hr : (0 : ℂ) ≤ (r : ℂ) := Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)),
     (Complex.ofReal_im r).symm⟩
  rw [show ((Real.exp (-2 * K₁ * t) : ℝ) : ℂ) • M - N =
      (((Real.exp (-2 * K₂ * t) : ℝ) : ℂ) • M - N) + (r : ℂ) • M by
    simp only [r]; push_cast; rw [sub_smul]; abel]
  exact (hcurv t ξ ht).add
    (((hL t ht).2.posSemidef (HilbertCStarBimodule.modInner_self_posSemidef ξ)).smul hr)

omit [DecidableEq ι] [Nonempty ι] in
/-- If jump operators of family `k` commute with those of family `l` (`k ≠ l`) and `inv l` pairs
adjoints, then every `v k i` commutes with `(v l j)ᴴ`. -/
lemma commute_conjTranspose_of_alicki {m : ℕ} {d : Fin m → ℕ}
    (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (inv : ∀ k, Equiv.Perm (Fin (d k)))
    (hv_star : ∀ k j, v k (inv k j) = (v k j)ᴴ)
    (hcomm : ∀ k l, k ≠ l → ∀ i j, v k i * v l j = v l j * v k i)
    {k l : Fin m} (hkl : k ≠ l) (i : Fin (d k)) (j : Fin (d l)) :
    v k i * (v l j)ᴴ = (v l j)ᴴ * v k i := by
  rw [← hv_star l j]; exact hcomm k l hkl i (inv l j)

omit [Nonempty ι] in
private lemma alickiGenerator_mul_comm {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    {w : Matrix ι ι ℂ} (hw : ∀ j, w * v j = v j * w) (hws : ∀ j, w * (v j)ᴴ = (v j)ᴴ * w)
    (A : Matrix ι ι ℂ) : alickiGenerator v ω (w * A) = w * alickiGenerator v ω A ∧
      alickiGenerator v ω (A * w) = alickiGenerator v ω A * w := by
  refine ⟨?_, ?_⟩
  · rw [alickiGenerator_apply, alickiGenerator_apply, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub w, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul]; congr 1 <;> congr 1
    · simp only [mul_sub, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (v j)ᴴ (v j) w, ← hw j, ← Matrix.mul_assoc (v j)ᴴ w (v j), ← hws j]
    · rw [← Matrix.mul_assoc (v j) w A, ← hw j, Matrix.mul_assoc w (v j) A,
        Matrix.mul_assoc w A (v j), ← mul_sub w, Matrix.mul_assoc]
  · rw [alickiGenerator_apply, alickiGenerator_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul _ _ w, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul]; congr 1 <;> congr 1
    · rw [Matrix.mul_assoc A w (v j), hw j, ← Matrix.mul_assoc A (v j) w,
        ← Matrix.mul_assoc (v j) A w, ← sub_mul, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc A w (v j), hw j, ← Matrix.mul_assoc A (v j) w,
        ← Matrix.mul_assoc (v j) A w, ← sub_mul, Matrix.mul_assoc, hws j, Matrix.mul_assoc]

omit [Nonempty ι] in
/-- Two Alicki generators whose jump operators mutually commute (with adjoint closure) commute as
linear operators on $M_n(\mathbb{C})$ (`thm:intertwining_QMS_very_commuting`, L1279). -/
theorem alickiGenerator_comp_commute {m : ℕ} {d : Fin m → ℕ}
    (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (inv : ∀ k, Equiv.Perm (Fin (d k))) (hv_star : ∀ k j, v k (inv k j) = (v k j)ᴴ)
    (hcomm : ∀ k l, k ≠ l → ∀ i j, v k i * v l j = v l j * v k i) (k l : Fin m) :
    (alickiGenerator (v k) (ω k)).comp (alickiGenerator (v l) (ω l)) =
      (alickiGenerator (v l) (ω l)).comp (alickiGenerator (v k) (ω k)) := by
  by_cases hkl : k = l; · subst hkl; rfl
  refine LinearMap.ext fun A ↦ ?_
  have hki : ∀ i, (∀ j, v k i * v l j = v l j * v k i) ∧
      (∀ j, v k i * (v l j)ᴴ = (v l j)ᴴ * v k i) := fun i ↦
    ⟨hcomm k l hkl i, commute_conjTranspose_of_alicki v inv hv_star hcomm hkl i⟩
  have hkis : ∀ i, (∀ j, (v k i)ᴴ * v l j = v l j * (v k i)ᴴ) ∧
      (∀ j, (v k i)ᴴ * (v l j)ᴴ = (v l j)ᴴ * (v k i)ᴴ) := fun i ↦ by
    rw [← hv_star k i]; exact hki (inv k i)
  change alickiGenerator (v k) (ω k) (alickiGenerator (v l) (ω l) A) =
    alickiGenerator (v l) (ω l) (alickiGenerator (v k) (ω k) A)
  conv_rhs => rw [alickiGenerator_apply (v k) (ω k), map_sum]
  rw [alickiGenerator_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have c1 := fun B ↦ alickiGenerator_mul_comm (v l) (ω l) (hki i).1 (hki i).2 B
  have c2 := fun B ↦ alickiGenerator_mul_comm (v l) (ω l) (hkis i).1 (hkis i).2 B
  conv_rhs => rw [map_sub, Matrix.smul_mul, Matrix.smul_mul, map_smul, map_smul, (c2 _).1, map_sub,
    (c1 _).1, (c1 _).2, (c2 _).2, map_sub, (c1 _).1, (c1 _).2]
  rw [Matrix.smul_mul, Matrix.smul_mul]

omit [Nonempty ι] in
private lemma sum_alickiGenerator_eq_concat {m : ℕ} {d : Fin m → ℕ}
    (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (e : (Σ k : Fin m, Fin (d k)) ≃ Fin (Fintype.card (Σ k : Fin m, Fin (d k)))) :
    ∑ k : Fin m, alickiGenerator (v k) (ω k) = alickiGenerator (fun p ↦ v (e.symm p).1 (e.symm p).2)
      (fun p ↦ ω (e.symm p).1 (e.symm p).2) := LinearMap.ext fun A ↦ by
  simp only [LinearMap.sum_apply, alickiGenerator_apply]; rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [e.symm_apply_apply]

/-- Sum of Alicki generators generates a QMS (`thm:intertwining_QMS_very_commuting`, L1279). -/
theorem sum_alickiGenerator_isQMSGenerator {m : ℕ} {d : Fin m → ℕ}
    (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (inv : ∀ k, Equiv.Perm (Fin (d k)))
    (hv_star : ∀ k j, v k (inv k j) = (v k j)ᴴ) (hω_neg : ∀ k j, ω k (inv k j) = -ω k j) :
    IsQMSGenerator (∑ k : Fin m, alickiGenerator (v k) (ω k)) := by
  let e := Fintype.equivFin (Σ k : Fin m, Fin (d k)); rw [sum_alickiGenerator_eq_concat v ω e]
  exact alickiGenerator_isQMSGenerator _ _ (e.symm.trans ((Equiv.sigmaCongrRight inv).trans e))
    (fun p ↦ by simp only [Equiv.trans_apply]; rw [e.symm_apply_apply]; exact hv_star _ _)
    (fun p ↦ by simp only [Equiv.trans_apply]; rw [e.symm_apply_apply]; exact hω_neg _ _)

/-- Sum of GNS-symmetric Alicki generators is `σ`-GNS-symmetric (L1279). -/
theorem sum_alickiGenerator_isGNSSymmetric {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {m : ℕ} {d : Fin m → ℕ} (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (inv : ∀ k, Equiv.Perm (Fin (d k)))
    (hv_star : ∀ k j, v k (inv k j) = (v k j)ᴴ) (hω_neg : ∀ k j, ω k (inv k j) = -ω k j)
    (hmod : ∀ k j, σ * v k j * σ⁻¹ = ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j) :
    IsGNSSymmetric σ (∑ k : Fin m, alickiGenerator (v k) (ω k)) := by
  let e := Fintype.equivFin (Σ k : Fin m, Fin (d k)); rw [sum_alickiGenerator_eq_concat v ω e]
  exact alickiGenerator_isGNSSymmetric hσ _ _ (e.symm.trans ((Equiv.sigmaCongrRight inv).trans e))
    (fun p ↦ by simp only [Equiv.trans_apply]; rw [e.symm_apply_apply]; exact hv_star _ _)
    (fun p ↦ by simp only [Equiv.trans_apply]; rw [e.symm_apply_apply]; exact hω_neg _ _)
    (fun p ↦ hmod (e.symm p).1 (e.symm p).2)

/-- Permanence of intertwining curvature (`thm:intertwining_QMS_very_commuting`, L1246–1311). -/
theorem sum_alickiGenerator_hasIntertwiningCurvature {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {m : ℕ} {d : Fin m → ℕ} (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (inv : ∀ k, Equiv.Perm (Fin (d k))) (hinv : ∀ k j, inv k (inv k j) = j)
    (hv_star : ∀ k j, v k (inv k j) = (v k j)ᴴ) (hω_neg : ∀ k j, ω k (inv k j) = -ω k j)
    (hmod : ∀ k j, σ * v k j * σ⁻¹ = ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j)
    (hcomm : ∀ k l, k ≠ l → ∀ i j, v k i * v l j = v l j * v k i)
    {K : ℝ} (Ck : ∀ k, FirstOrderDiffCalc hσ (alickiGenerator (v k) (ω k)))
    (hK : ∀ k, HasIntertwiningCurvature (Ck k) K)
    (C : FirstOrderDiffCalc hσ (∑ k : Fin m, alickiGenerator (v k) (ω k))) :
    HasIntertwiningCurvature C K := by
  let N := Fintype.card (Σ k : Fin m, Fin (d k)); let e := Fintype.equivFin (Σ k : Fin m, Fin (d k))
  let V : Fin N → Matrix ι ι ℂ := fun p ↦ v (e.symm p).1 (e.symm p).2
  let Ω : Fin N → ℝ := fun p ↦ ω (e.symm p).1 (e.symm p).2
  let Inv : Equiv.Perm (Fin N) := e.symm.trans ((Equiv.sigmaCongrRight inv).trans e)
  let Lk : Fin m → _ := fun k ↦ alickiGenerator (v k) (ω k)
  have hInv : ∀ p, Inv (Inv p) = p := fun p ↦ by simp [Inv, hinv]
  have hV_star : ∀ p, V (Inv p) = (V p)ᴴ := fun p ↦ by
    simp only [V, Inv, Equiv.trans_apply]; rw [e.symm_apply_apply]; exact hv_star _ _
  have hΩ_neg : ∀ p, Ω (Inv p) = -Ω p := fun p ↦ by
    simp only [Ω, Inv, Equiv.trans_apply]; rw [e.symm_apply_apply]; exact hω_neg _ _
  have hMod : ∀ p, σ * V p * σ⁻¹ = ((Real.exp (-Ω p) : ℝ) : ℂ) • V p := fun p ↦ hmod _ _
  have hL_eq : alickiGenerator V Ω = ∑ k : Fin m, Lk k := (sum_alickiGenerator_eq_concat v ω e).symm
  let Csub := alickiSubFODC hσ V Ω Inv hV_star hΩ_neg hMod
  refine hasIntertwiningCurvature_of_eq hL_eq Csub C ?_
  rw [hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V Csub
    (alickiGenerator_isQMSGenerator V Ω Inv hV_star hΩ_neg) K]
  let CkSub : ∀ k, FirstOrderDiffCalc hσ (Lk k) := fun k ↦
    alickiSubFODC hσ (v k) (ω k) (inv k) (hv_star k) (hω_neg k) (hmod k)
  have hLk_gen : ∀ k, IsQMSGenerator (Lk k) :=
    fun k ↦ alickiGenerator_isQMSGenerator _ _ (inv k) (hv_star k) (hω_neg k)
  have hLk_sym : ∀ k, IsGNSSymmetric σ (Lk k) :=
    fun k ↦ alickiGenerator_isGNSSymmetric hσ _ _ (inv k) (hv_star k) (hω_neg k) (hmod k)
  choose Lveck hLveck_inter hLveck_J hLveck_V hLveck_G2 using fun k ↦
    (hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V (CkSub k) (hLk_gen k) K).mp
      (hasIntertwiningCurvature_of_eq rfl (Ck k) (CkSub k) (hK k))
  let slice : ∀ k, AlickiTuple N ι → AlickiTuple (d k) ι := fun k ξ ↦ ⟨fun j ↦ ξ.val (e ⟨k, j⟩)⟩
  have hslice_mem : ∀ {ξ}, ξ ∈ alickiSubmodule V Ω → ∀ k, slice k ξ ∈ alickiSubmodule (v k) (ω k) :=
    fun hξ k ↦ Submodule.span_induction (fun _ ⟨A, B, h⟩ ↦ by
        subst h; rw [show slice k (HilbertCStarBimodule.rightAct (alickiPartial V Ω A) B) =
            HilbertCStarBimodule.rightAct (alickiPartial (v k) (ω k) A) B from
          AlickiTuple.ext (funext fun j ↦ by
            simp only [slice, alickiTuple_rightAct_val, alickiPartial_apply, V, Ω]
            rw [e.symm_apply_apply])]
        exact mem_alickiSubmodule_rightAct_partial (v k) (ω k) A B)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun c _ _ ↦ Submodule.smul_mem _ c) hξ
  let ssub : ∀ k, Csub.F →ₗ[ℂ] (CkSub k).F := fun k ↦
    { toFun := fun ξ ↦ ⟨slice k ξ.1, hslice_mem ξ.2 k⟩, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let LvecAmb : Csub.F →ₗ[ℂ] AlickiTuple N ι :=
    (alickiTupleEquiv N ι).symm.toLinearMap.comp (LinearMap.pi fun p ↦
      ({ toFun := fun x ↦ x.1.val (e.symm p).2, map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (CkSub (e.symm p).1).F →ₗ[ℂ] Matrix ι ι ℂ).comp
          ((Lveck (e.symm p).1).comp (ssub (e.symm p).1)) +
      (∑ l ∈ Finset.univ.erase (e.symm p).1, Lk l).comp
        ({ toFun := fun ξ ↦ ξ.1.val p, map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : Csub.F →ₗ[ℂ] Matrix ι ι ℂ))
  have hLvecAmb_e : ∀ (ξ : Csub.F) (k : Fin m) (j : Fin (d k)), (LvecAmb ξ).val (e ⟨k, j⟩) =
      (Lveck k (ssub k ξ)).1.val j + ∑ l ∈ Finset.univ.erase k, Lk l (ξ.1.val (e ⟨k, j⟩)) :=
    fun ξ k j ↦ by
      change (Lveck (e.symm (e ⟨k, j⟩)).1 (ssub (e.symm (e ⟨k, j⟩)).1 ξ)).1.val
          (e.symm (e ⟨k, j⟩)).2 + (∑ l ∈ Finset.univ.erase (e.symm (e ⟨k, j⟩)).1, Lk l)
          (ξ.1.val (e ⟨k, j⟩)) = _; rw [e.symm_apply_apply, LinearMap.sum_apply]
  let U := (alickiSubmodule V Ω).map (toGNSBimodule (AlickiTuple N ι) hσ).toLinearMap
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  have hmem_U : ∀ {x : GNSBimodule (AlickiTuple N ι) hσ}, x ∈ U → x.toVal ∈ alickiSubmodule V Ω :=
    by rintro x ⟨y, hy, rfl⟩; exact hy
  let P_F : AlickiTuple N ι →ₗ[ℂ] Csub.F :=
    { toFun := fun ζ ↦ ⟨(U.starProjection (toGNSBimodule _ hσ ζ)).toVal,
        hmem_U (U.starProjection_apply_mem _)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by dsimp; rw [map_add, map_add]; rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| by dsimp; rw [map_smul, map_smul]; rfl }
  have hPF_orth : ∀ ζ ξ, ξ ∈ alickiSubmodule V Ω → gnsBimoduleInner σ (ζ - (P_F ζ).1) ξ = 0 :=
    fun ζ ξ hξ ↦ U.starProjection_inner_eq_zero _ _ ⟨ξ, hξ, rfl⟩
  have hPF_V : ∀ (s : ℝ) (ζ : AlickiTuple N ι), P_F (alickiV σ Ω s ζ) = Csub.V s (P_F ζ) :=
    fun s ζ ↦ Subtype.ext <| congrArg GNSBimodule.toVal <|
      U.eq_starProjection_of_mem_of_inner_eq_zero (u := toGNSBimodule _ hσ (alickiV σ Ω s ζ))
        ⟨_, (Csub.V s (P_F ζ)).2, rfl⟩ fun w hw ↦ by
          have hVid : alickiV σ Ω s (alickiV σ Ω (-s) w.toVal) = w.toVal := by
            rw [← LinearMap.comp_apply, ← alickiV_add σ hσ, add_neg_cancel, alickiV_zero σ hσ]; rfl
          change gnsBimoduleInner σ (alickiV σ Ω s ζ - alickiV σ Ω s (P_F ζ).1) w.toVal = 0
          rw [← map_sub, ← hVid, alickiV_isometry hσ Ω s]
          exact hPF_orth ζ _ (alickiSubmodule_alickiV_mem hσ V Ω hMod (-s) (hmem_U hw))
  have hPF_J : ∀ ζ : AlickiTuple N ι, P_F (alickiJ σ Inv ζ) = Csub.J (P_F ζ) :=
    fun ζ ↦ Subtype.ext <| congrArg GNSBimodule.toVal <|
      U.eq_starProjection_of_mem_of_inner_eq_zero (u := toGNSBimodule _ hσ (alickiJ σ Inv ζ))
        ⟨_, (Csub.J (P_F ζ)).2, rfl⟩ fun w hw ↦ by
          have hJinv : alickiJ σ Inv (alickiJ σ Inv w.toVal) = w.toVal := AlickiTuple.ext
            (funext fun j ↦ by
              change -modularPower σ (1 / 2 : ℂ)
                (-modularPower σ (1 / 2 : ℂ) (w.toVal.val (Inv (Inv j)))ᴴ)ᴴ = _
              rw [hInv j, Matrix.conjTranspose_neg, ← modularPowerLin_apply, map_neg, neg_neg,
                modularPowerLin_apply]
              have h1 := modularPower_conjTranspose_real hσ (1 / 2 : ℝ) (w.toVal.val j)ᴴ
              simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
                Matrix.conjTranspose_conjTranspose] at h1
              rw [h1, ← modularPower_add hσ, add_neg_cancel, modularPower_zero hσ])
          change gnsBimoduleInner σ (alickiJ σ Inv ζ - alickiJ σ Inv (P_F ζ).1) w.toVal = 0
          rw [← map_sub, ← hJinv, alickiJ_inner hσ Inv, ← gnsBimoduleInner_conj_symm hσ.isHermitian,
            hPF_orth ζ _ (alickiSubmodule_alickiJ_mem hσ V Ω Inv hV_star hΩ_neg hMod (hmem_U hw)),
            star_zero]
  refine ⟨P_F.comp LvecAmb, fun A ↦ ?_, fun ξ ↦ ?_, fun s ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have hssub_part : ∀ k, ssub k (Csub.partialMap A) = (CkSub k).partialMap A := fun k ↦
      Subtype.ext (AlickiTuple.ext (funext fun j ↦ by
        change ((Real.exp (-Ω (e ⟨k, j⟩) / 4) : ℝ) : ℂ) • (V (e ⟨k, j⟩) * A - A * V (e ⟨k, j⟩)) =
          ((Real.exp (-ω k j / 4) : ℝ) : ℂ) • (v k j * A - A * v k j)
        dsimp only [V, Ω]; rw [e.symm_apply_apply]))
    have hamb : LvecAmb (Csub.partialMap A) = (Csub.partialMap (alickiGenerator V Ω A)).1 := by
      refine AlickiTuple.ext (funext fun p ↦ ?_); obtain ⟨⟨k, i⟩, rfl⟩ := e.surjective p
      rw [hLvecAmb_e, hssub_part k, hLveck_inter k A]
      change (alickiPartial (v k) (ω k) (Lk k A)).val i +
          ∑ l ∈ Finset.univ.erase k, Lk l ((alickiPartial V Ω A).val (e ⟨k, i⟩)) =
        (alickiPartial V Ω (alickiGenerator V Ω A)).val (e ⟨k, i⟩)
      rw [hL_eq, show (alickiPartial V Ω ((∑ l : Fin m, Lk l) A)).val (e ⟨k, i⟩) =
            (alickiPartial (v k) (ω k) ((∑ l : Fin m, Lk l) A)).val i by
          simp only [alickiPartial_apply, V, Ω]; rw [e.symm_apply_apply],
        LinearMap.sum_apply, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      change _ = (alickiPartial (v k) (ω k) (Lk k A)).val i + ((alickiTupleEquiv (d k) ι)
        (∑ l ∈ Finset.univ.erase k, alickiPartial (v k) (ω k) (Lk l A))) i
      rw [map_sum, Finset.sum_apply]; congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
      have hc := fun B ↦ alickiGenerator_mul_comm (v l) (ω l) (hcomm k l hkl i)
        (commute_conjTranspose_of_alicki v inv hv_star hcomm hkl i) B
      change Lk l ((alickiPartial V Ω A).val (e ⟨k, i⟩)) =
        (alickiPartial (v k) (ω k) (Lk l A)).val i
      simp only [alickiPartial_apply, V, Ω, Lk, map_smul, map_sub]
      rw [e.symm_apply_apply, (hc A).1, (hc A).2]
    change P_F (LvecAmb (Csub.partialMap A)) = _; rw [hamb]
    let pA : AlickiTuple N ι := (Csub.partialMap (alickiGenerator V Ω A)).1
    exact Subtype.ext <| congrArg GNSBimodule.toVal
      (U.eq_starProjection_of_mem_of_inner_eq_zero (u := toGNSBimodule _ hσ pA)
        (v := toGNSBimodule _ hσ pA) ⟨pA, (Csub.partialMap _).2, rfl⟩
        fun _ _ ↦ by rw [sub_self, inner_zero_left])
  · change Csub.J (P_F (LvecAmb ξ)) = P_F (LvecAmb (Csub.J ξ)); rw [← hPF_J]
    refine congrArg P_F (AlickiTuple.ext (funext fun p ↦ ?_))
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective p
    have h1 := congrArg (fun x : (CkSub k).F ↦ x.1.val j) (hLveck_J k (ssub k ξ))
    have hInv_e : Inv (e ⟨k, j⟩) = e ⟨k, inv k j⟩ := by simp [Inv]
    have hsliceJ : ssub k (Csub.J ξ) = (CkSub k).J (ssub k ξ) := Subtype.ext (AlickiTuple.ext
      (funext fun r ↦ by
        change -modularPower σ (1 / 2) (ξ.1.val (Inv (e ⟨k, r⟩)))ᴴ =
          -modularPower σ (1 / 2) (ξ.1.val (e ⟨k, inv k r⟩))ᴴ; simp [Inv]))
    rw [alickiJ_apply, hInv_e, hLvecAmb_e ξ k (inv k j), hLvecAmb_e (Csub.J ξ) k j, hsliceJ,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sum, ← modularPowerLin_apply, map_add,
      map_sum, neg_add]
    change (CkSub k).J (Lveck k (ssub k ξ)) |>.1.val j + _ = _; rw [h1]; congr 1
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    change -modularPower σ (1 / 2) (Lk l (ξ.1.val (e ⟨k, inv k j⟩)))ᴴ =
      Lk l (-modularPower σ (1 / 2) (ξ.1.val (Inv (e ⟨k, j⟩)))ᴴ)
    rw [hInv_e, ← (hLk_gen l).isStarPreserving.map_conjTranspose,
      ← (hLk_gen l).isGNSSymmetric_commute_modularPower hσ (hLk_sym l), map_neg]
  · change P_F (LvecAmb (Csub.V s ξ)) = Csub.V s (P_F (LvecAmb ξ)); rw [← hPF_V]
    refine congrArg P_F (AlickiTuple.ext (funext fun p ↦ ?_))
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective p
    have h1 := congrArg (fun x : (CkSub k).F ↦ x.1.val j) (hLveck_V k s (ssub k ξ))
    have hsliceV : ssub k (Csub.V s ξ) = (CkSub k).V s (ssub k ξ) := Subtype.ext (AlickiTuple.ext
      (funext fun r ↦ by
        change Complex.exp (Complex.I * ((Ω (e ⟨k, r⟩) * s : ℝ) : ℂ)) • _ =
          Complex.exp (Complex.I * ((ω k r * s : ℝ) : ℂ)) • _; dsimp only [Ω]
        rw [e.symm_apply_apply]; rfl))
    rw [alickiV_apply, hLvecAmb_e (Csub.V s ξ) k j, hLvecAmb_e ξ k j, hsliceV, h1,
      ← modularPowerLin_apply, map_add, map_sum, smul_add, Finset.smul_sum]; congr 1
    · change Complex.exp (Complex.I * ((ω k j * s : ℝ) : ℂ)) • _ =
        Complex.exp (Complex.I * ((Ω (e ⟨k, j⟩) * s : ℝ) : ℂ)) • _
      dsimp only [Ω]; rw [e.symm_apply_apply]; rfl
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      change Lk l (Complex.exp (Complex.I * ((Ω (e ⟨k, j⟩) * s : ℝ) : ℂ)) •
          modularPower σ (Complex.I * s) (ξ.1.val (e ⟨k, j⟩))) =
        Complex.exp (Complex.I * ((Ω (e ⟨k, j⟩) * s : ℝ) : ℂ)) •
          modularPower σ (Complex.I * s) (Lk l (ξ.1.val (e ⟨k, j⟩)))
      rw [map_smul, (hLk_gen l).isGNSSymmetric_commute_modularPower hσ (hLk_sym l)]
  · have hML : HilbertCStarBimodule.modInner ((P_F.comp LvecAmb) ξ) ξ =
        HilbertCStarBimodule.modInner (LvecAmb ξ) ξ.1 := by
      let dξ := LvecAmb ξ - (P_F (LvecAmb ξ)).1
      have hσM : σ * HilbertCStarBimodule.modInner dξ ξ.1 = 0 :=
        eq_zero_of_forall_normTrace_mul_eq_zero fun B ↦ by
          have h0 := hPF_orth (LvecAmb ξ) _ (alickiSubmodule_rightAct_mem V Ω ξ.2 B)
          rwa [gnsBimoduleInner_def, modInner_rightAct_right, Matrix.mul_assoc,
            normTrace_mul_comm (HilbertCStarBimodule.modInner dξ ξ.1) _, Matrix.mul_assoc] at h0
      have h0 : HilbertCStarBimodule.modInner dξ ξ.1 = 0 := by
        rw [← Matrix.one_mul (HilbertCStarBimodule.modInner dξ ξ.1),
          ← Matrix.nonsing_inv_mul σ ((Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit),
          Matrix.mul_assoc, hσM, Matrix.mul_zero]
      rw [modInner_sub_left, sub_eq_zero] at h0; exact h0.symm
    have hMR : HilbertCStarBimodule.modInner ξ ((P_F.comp LvecAmb) ξ) =
        HilbertCStarBimodule.modInner ξ.1 (LvecAmb ξ) := by
      rw [← modInner_conjTranspose ((P_F.comp LvecAmb) ξ) ξ, hML, modInner_conjTranspose]
    have hmi_s : ∀ η ζ : AlickiTuple N ι, HilbertCStarBimodule.modInner η ζ =
        ∑ k : Fin m, HilbertCStarBimodule.modInner (slice k η) (slice k ζ) := fun η ζ ↦ by
      rw [alickiTuple_modInner, ← Equiv.sum_comp e, Fintype.sum_sigma]; rfl
    have hdecomp : (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (LvecAmb ξ) ξ.1 +
          HilbertCStarBimodule.modInner ξ.1 (LvecAmb ξ) -
          (∑ l : Fin m, Lk l) (HilbertCStarBimodule.modInner ξ.1 ξ.1)) -
        (K : ℂ) • HilbertCStarBimodule.modInner ξ.1 ξ.1 =
      (∑ k : Fin m, ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lveck k (ssub k ξ)) (ssub k ξ) +
          HilbertCStarBimodule.modInner (ssub k ξ) (Lveck k (ssub k ξ)) -
          Lk k (HilbertCStarBimodule.modInner (slice k ξ.1) (slice k ξ.1))) -
        (K : ℂ) • HilbertCStarBimodule.modInner (slice k ξ.1) (slice k ξ.1))) +
      ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ∑ j : Fin (d k),
        carreDuChamp (Lk l) ((slice k ξ.1).val j) ((slice k ξ.1).val j) := by
      rw [hmi_s (LvecAmb ξ) ξ.1, hmi_s ξ.1 (LvecAmb ξ), hmi_s ξ.1 ξ.1]
      have hLs : (∑ l : Fin m, Lk l)
            (∑ k : Fin m, HilbertCStarBimodule.modInner (slice k ξ.1) (slice k ξ.1)) =
          ∑ k : Fin m, (Lk k (HilbertCStarBimodule.modInner (slice k ξ.1) (slice k ξ.1)) +
            ∑ l ∈ Finset.univ.erase k, ∑ j : Fin (d k),
              Lk l (((slice k ξ.1).val j)ᴴ * (slice k ξ.1).val j)) := by
        rw [LinearMap.sum_apply, Finset.sum_congr rfl fun l _ ↦ map_sum (Lk l) _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
        exact Finset.sum_congr rfl fun l _ ↦ by rw [alickiTuple_modInner]; exact map_sum (Lk l) _ _
      rw [hLs, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htL : HilbertCStarBimodule.modInner (slice k (LvecAmb ξ)) (slice k ξ.1) =
          HilbertCStarBimodule.modInner (Lveck k (ssub k ξ)) (ssub k ξ) +
          ∑ l ∈ Finset.univ.erase k, ∑ j : Fin (d k),
            (Lk l ((slice k ξ.1).val j))ᴴ * (slice k ξ.1).val j := by
        change (∑ j, ((slice k (LvecAmb ξ)).val j)ᴴ * (slice k ξ.1).val j) =
          HilbertCStarBimodule.modInner (Lveck k (ssub k ξ)).1 (slice k ξ.1) + _
        simp only [alickiTuple_modInner, slice, hLvecAmb_e, Matrix.conjTranspose_add,
          Matrix.conjTranspose_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
        exact congrArg _ Finset.sum_comm
      have htR : HilbertCStarBimodule.modInner (slice k ξ.1) (slice k (LvecAmb ξ)) =
          HilbertCStarBimodule.modInner (ssub k ξ) (Lveck k (ssub k ξ)) +
          ∑ l ∈ Finset.univ.erase k, ∑ j : Fin (d k),
            ((slice k ξ.1).val j)ᴴ * Lk l ((slice k ξ.1).val j) := by
        change (∑ j, ((slice k ξ.1).val j)ᴴ * (slice k (LvecAmb ξ)).val j) =
          HilbertCStarBimodule.modInner (slice k ξ.1) (Lveck k (ssub k ξ)).1 + _
        simp only [alickiTuple_modInner, slice, hLvecAmb_e, mul_add, Matrix.mul_sum,
          Finset.sum_add_distrib]; exact congrArg _ Finset.sum_comm
      rw [htL, htR]; simp only [carreDuChamp_def, ← Finset.smul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]; rw [sub_add_eq_add_sub, ← smul_add]; congr 2; abel
    rw [hML, hMR, show HilbertCStarBimodule.modInner ξ ξ =
        HilbertCStarBimodule.modInner ξ.1 ξ.1 from rfl,
      LinearMap.congr_fun hL_eq (HilbertCStarBimodule.modInner ξ.1 ξ.1)]
    change ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (LvecAmb ξ) ξ.1 +
          HilbertCStarBimodule.modInner ξ.1 (LvecAmb ξ) -
          (∑ l : Fin m, Lk l) (HilbertCStarBimodule.modInner ξ.1 ξ.1)) -
        (K : ℂ) • HilbertCStarBimodule.modInner ξ.1 ξ.1).PosSemidef
    rw [hdecomp]; exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hLveck_G2 k _).add
      (Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_sum _ fun l _ ↦
        Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
          simpa using carreDuChamp_completePos (hLk_gen l) 1 (fun _ ↦ (slice k ξ.1).val j)
            (fun _ ↦ 1))

/-- Sum of Alicki generators under the sharp set-equality repair (`Set.range (v k) = Set.range
(fun j ↦ (v k j)ᴴ)` with injectivity and nonvanishing) generates a quantum Markov semigroup. -/
theorem sum_alickiGenerator_isQMSGenerator_of_range_eq {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {m : ℕ} {d : Fin m → ℕ} (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (hv_inj : ∀ k, Function.Injective (v k))
    (hv_range : ∀ k, Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ))
    (hv_ne : ∀ k j, v k j ≠ 0)
    (hmod : ∀ k j, σ * v k j * σ⁻¹ = ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j) :
    IsQMSGenerator (∑ k : Fin m, alickiGenerator (v k) (ω k)) :=
  let inv (k) := alickiInvOfRangeEq (v k) (hv_inj k) (hv_range k)
  let hv_star (k j) := alickiInvOfRangeEq_apply (v k) (hv_inj k) (hv_range k) j
  let hω_neg (k) := alicki_omega_neg_of_mod hσ (v k) (ω k) (inv k) (hv_ne k) (hv_star k) (hmod k)
  sum_alickiGenerator_isQMSGenerator v ω inv hv_star hω_neg

/-- Sum of Alicki generators under the sharp set-equality repair is `σ`-GNS-symmetric. -/
theorem sum_alickiGenerator_isGNSSymmetric_of_range_eq {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {m : ℕ} {d : Fin m → ℕ} (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (hv_inj : ∀ k, Function.Injective (v k))
    (hv_range : ∀ k, Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ))
    (hv_ne : ∀ k j, v k j ≠ 0)
    (hmod : ∀ k j, σ * v k j * σ⁻¹ = ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j) :
    IsGNSSymmetric σ (∑ k : Fin m, alickiGenerator (v k) (ω k)) :=
  let inv (k) := alickiInvOfRangeEq (v k) (hv_inj k) (hv_range k)
  let hv_star (k j) := alickiInvOfRangeEq_apply (v k) (hv_inj k) (hv_range k) j
  let hω_neg (k) := alicki_omega_neg_of_mod hσ (v k) (ω k) (inv k) (hv_ne k) (hv_star k) (hmod k)
  sum_alickiGenerator_isGNSSymmetric hσ v ω inv hv_star hω_neg hmod

/-- Permanence of intertwining curvature (`thm:intertwining_QMS_very_commuting`) under the sharp
set-equality repair (`Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ)` with injectivity and
nonvanishing, ruling out the duplicate-jump counterexample `alicki_set_eq_counterexample`). -/
theorem sum_alickiGenerator_hasIntertwiningCurvature_of_range_eq {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {m : ℕ} {d : Fin m → ℕ} (v : ∀ k, Fin (d k) → Matrix ι ι ℂ) (ω : ∀ k, Fin (d k) → ℝ)
    (hv_inj : ∀ k, Function.Injective (v k))
    (hv_range : ∀ k, Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ))
    (hv_ne : ∀ k j, v k j ≠ 0)
    (hmod : ∀ k j, σ * v k j * σ⁻¹ = ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j)
    (hcomm : ∀ k l, k ≠ l → ∀ i j, v k i * v l j = v l j * v k i)
    {K : ℝ} (Ck : ∀ k, FirstOrderDiffCalc hσ (alickiGenerator (v k) (ω k)))
    (hK : ∀ k, HasIntertwiningCurvature (Ck k) K)
    (C : FirstOrderDiffCalc hσ (∑ k : Fin m, alickiGenerator (v k) (ω k))) :
    HasIntertwiningCurvature C K :=
  let inv (k) := alickiInvOfRangeEq (v k) (hv_inj k) (hv_range k)
  have hinv (k j) := alickiInvOfRangeEq_involutive (v k) (hv_inj k) (hv_range k) j
  have hv_star (k j) := alickiInvOfRangeEq_apply (v k) (hv_inj k) (hv_range k) j
  have hω_neg (k) := alicki_omega_neg_of_mod hσ (v k) (ω k) (inv k) (hv_ne k) (hv_star k) (hmod k)
  sum_alickiGenerator_hasIntertwiningCurvature hσ v ω inv hinv hv_star hω_neg hmod hcomm Ck hK C

omit [DecidableEq ι] [Nonempty ι] in
/-- Single-projection Lindblad generator $A \mapsto pA + Ap - 2pAp = [p, [p, A]]$. -/
noncomputable def projGenerator (p : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := p * A + A * p - (2 : ℂ) • (p * A * p)
  map_add' A B := by simp only [mul_add, add_mul, smul_add]; abel
  map_smul' c A := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_sub, smul_comm (2 : ℂ) c]

omit [DecidableEq ι] [Nonempty ι] in
/-- Weighted sum $\mathcal{L}(A) = \sum_{k=1}^d \alpha_k (p_k A + A p_k - 2 p_k A p_k)$. -/
noncomputable def commutingProjectionsGenerator {d : ℕ} (p : Fin d → Matrix ι ι ℂ)
    (α : Fin d → ℝ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ k : Fin d, ((α k : ℝ) : ℂ) • projGenerator (p k)

omit [Nonempty ι] in
private lemma proj_compl_identities {p : Matrix ι ι ℂ} (hp_idem : p * p = p) :
    p * (1 - p) = 0 ∧ (1 - p) * p = 0 ∧ (1 - p) * (1 - p) = 1 - p :=
  ⟨by rw [mul_sub, mul_one, hp_idem, sub_self], by rw [sub_mul, one_mul, hp_idem, sub_self],
   calc (1 - p) * (1 - p) = 1 - p - p + p * p := by noncomm_ring
     _ = 1 - p := by rw [hp_idem]; abel⟩

omit [Nonempty ι] in
private lemma smul_projGenerator_eq_alickiGenerator {p : Matrix ι ι ℂ} (hp_herm : p.IsHermitian)
    (hp_idem : p * p = p) {α : ℝ} (hα : 0 < α) : ((α : ℝ) : ℂ) • projGenerator p =
      alickiGenerator ![((Real.sqrt α : ℝ) : ℂ) • p] (0 : Fin 1 → ℝ) := LinearMap.ext fun A ↦ by
  change ((α : ℝ) : ℂ) • (p * A + A * p - (2 : ℂ) • (p * A * p)) = _
  rw [alickiGenerator_apply, Fin.sum_univ_one]
  simp only [Pi.zero_apply, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
    Matrix.cons_val_zero, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    hp_herm.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hα.le, ← smul_sub]
  congr 1
  calc p * A + A * p - (2 : ℂ) • (p * A * p)
      = (p * p) * A - p * (A * p) - (p * A * p - A * (p * p)) := by
          rw [hp_idem, two_smul, Matrix.mul_assoc]; abel
    _ = p * (p * A - A * p) - (p * A - A * p) * p := by noncomm_ring

/-- For a single orthogonal projection $p$ and $\alpha > 0$, $\alpha (pA + Ap - 2pAp)$ has
intertwining curvature bounded below by $\alpha$ (Section 3.2, lines 1321–1353). -/
theorem singleProjection_hasIntertwiningCurvature {p : Matrix ι ι ℂ} (hp_herm : p.IsHermitian)
    (hp_idem : p * p = p) {α : ℝ} (hα : 0 < α)
    (C : FirstOrderDiffCalc Matrix.PosDef.one (((α : ℝ) : ℂ) • projGenerator p)) :
    HasIntertwiningCurvature C α := by
  let v : Fin 1 → Matrix ι ι ℂ := ![((Real.sqrt α : ℝ) : ℂ) • p]
  let ω : Fin 1 → ℝ := 0; let inv : Equiv.Perm (Fin 1) := 1
  let Lp := ((α : ℝ) : ℂ) • projGenerator p
  have hv_star : ∀ j, v (inv j) = (v j)ᴴ := fun j ↦ by
    fin_cases j; simp [v, inv, Matrix.conjTranspose_smul, hp_herm.eq]
  have hLeq : alickiGenerator v ω = Lp :=
    (smul_projGenerator_eq_alickiGenerator hp_herm hp_idem hα).symm
  let C0 := alickiSubFODC Matrix.PosDef.one v ω inv hv_star (fun _ ↦ by simp [ω])
    (fun _ ↦ by simp [ω])
  refine hasIntertwiningCurvature_of_eq hLeq C0 C ?_
  have hL_alicki := alickiGenerator_isQMSGenerator v ω inv hv_star fun _ ↦ by simp [ω]
  rw [hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V C0 hL_alicki α]
  have hmem_L : ∀ ξ ∈ alickiSubmodule v ω,
      (⟨fun j ↦ Lp (ξ.val j)⟩ : AlickiTuple 1 ι) ∈ alickiSubmodule v ω := fun ξ hξ ↦ by
    rw [show (⟨fun j ↦ Lp (ξ.val j)⟩ : AlickiTuple 1 ι) =
        ((α : ℝ) : ℂ) • (HilbertCStarBimodule.leftAct p ξ + HilbertCStarBimodule.rightAct ξ p -
          (2 : ℂ) • HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct p ξ) p) from
      AlickiTuple.ext (funext fun _ ↦ rfl)]
    exact Submodule.smul_mem _ _ (sub_mem (add_mem (alickiSubmodule_leftAct_mem v ω p hξ)
      (alickiSubmodule_rightAct_mem v ω hξ p))
      (Submodule.smul_mem _ _ (alickiSubmodule_rightAct_mem v ω
        (alickiSubmodule_leftAct_mem v ω p hξ) p)))
  let Lvec : C0.F →ₗ[ℂ] C0.F := ((2 * α : ℝ) : ℂ) • LinearMap.id -
    { toFun := fun ξ ↦ ⟨⟨fun j ↦ Lp (ξ.1.val j)⟩, hmem_L ξ.1 ξ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| AlickiTuple.ext (funext fun _ ↦ map_add Lp _ _)
      map_smul' := fun c _ ↦ Subtype.ext <| AlickiTuple.ext (funext fun _ ↦ map_smul Lp c _) }
  have hmod1 : ∀ (z : ℂ) (M : Matrix ι ι ℂ), modularPower (1 : Matrix ι ι ℂ) z M = M := fun z M ↦
    by simpa using modularPower_conj_eq_exp_smul Matrix.PosDef.one (M := M) (ω := 0) (by simp) z
  refine ⟨Lvec, fun A ↦ ?_, fun ξ ↦ ?_, fun s ξ ↦ ?_, fun ξ ↦ ?_⟩
  · refine Subtype.ext <| AlickiTuple.ext (funext fun j ↦ ?_); fin_cases j
    change ((2 * α : ℝ) : ℂ) • (alickiPartial v ω A).val 0 - Lp ((alickiPartial v ω A).val 0) =
      (alickiPartial v ω (alickiGenerator v ω A)).val 0
    have hpart : ∀ B, (alickiPartial v ω B).val 0 = ((Real.sqrt α : ℝ) : ℂ) • (p * B - B * p) :=
      fun B ↦ by simp [alickiPartial_apply, ω, v, smul_sub]
    have hp1 : projGenerator p (p * A - A * p) = p * A - A * p := by
      change p * (p * A - A * p) + (p * A - A * p) * p - (2 : ℂ) • (p * (p * A - A * p) * p) = _
      simp only [mul_sub, sub_mul, Matrix.mul_assoc, two_smul]
      rw [← Matrix.mul_assoc p p A, ← Matrix.mul_assoc p p (A * p), hp_idem]; abel
    have hp2 : p * projGenerator p A - projGenerator p A * p = p * A - A * p := by
      change p * (p * A + A * p - (2 : ℂ) • (p * A * p)) -
          (p * A + A * p - (2 : ℂ) • (p * A * p)) * p = _
      simp only [mul_sub, mul_add, sub_mul, add_mul, Matrix.mul_assoc, two_smul]
      rw [← Matrix.mul_assoc p p A, ← Matrix.mul_assoc p p (A * p), hp_idem]; abel
    rw [hpart A, hpart, hLeq]
    change ((2 * α : ℝ) : ℂ) • (((Real.sqrt α : ℝ) : ℂ) • (p * A - A * p)) -
        ((α : ℝ) : ℂ) • projGenerator p (((Real.sqrt α : ℝ) : ℂ) • (p * A - A * p)) =
      ((Real.sqrt α : ℝ) : ℂ) • (p * (((α : ℝ) : ℂ) • projGenerator p A) -
        (((α : ℝ) : ℂ) • projGenerator p A) * p)
    rw [map_smul, hp1, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hp2, smul_smul, smul_smul,
      smul_smul, ← sub_smul]; congr 1; push_cast; ring
  · refine Subtype.ext <| AlickiTuple.ext (funext fun j ↦ ?_); fin_cases j
    change -modularPower 1 (1 / 2) (((2 * α : ℝ) : ℂ) • ξ.1.val 0 - Lp (ξ.1.val 0))ᴴ =
      ((2 * α : ℝ) : ℂ) • (-modularPower 1 (1 / 2) (ξ.1.val 0)ᴴ) -
        Lp (-modularPower 1 (1 / 2) (ξ.1.val 0)ᴴ)
    rw [hmod1, hmod1, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, map_neg, smul_neg, show Lp = alickiGenerator v ω from hLeq.symm,
      ← hL_alicki.isStarPreserving.map_conjTranspose]; abel
  · have hV1 : ∀ η : AlickiTuple 1 ι, alickiV 1 ω s η = η := fun _ ↦ AlickiTuple.ext (funext
      fun k ↦ by fin_cases k; simp [alickiV_apply, ω, hmod1])
    refine Subtype.ext <| AlickiTuple.ext (funext fun j ↦ ?_); fin_cases j
    change (Lvec ⟨alickiV 1 ω s ξ.1, _⟩).1.val 0 = (alickiV 1 ω s (Lvec ξ).1).val 0
    simp only [hV1]; rfl
  · set X := ξ.1.val 0; set Cmat : Matrix ι ι ℂ := p * X * p + (1 - p) * X * (1 - p)
    obtain ⟨hpq, hqp, hq2⟩ := proj_compl_identities hp_idem
    have hid : (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
          HilbertCStarBimodule.modInner ξ (Lvec ξ) -
          alickiGenerator v ω (HilbertCStarBimodule.modInner ξ ξ)) -
        (α : ℂ) • HilbertCStarBimodule.modInner ξ ξ = ((α : ℝ) : ℂ) • (Cmatᴴ * Cmat) := by
      have hpq' : ∀ M, p * ((1 - p) * M) = 0 := fun _ ↦ by rw [← Matrix.mul_assoc, hpq, zero_mul]
      have hqp' : ∀ M, (1 - p) * (p * M) = 0 := fun _ ↦ by rw [← Matrix.mul_assoc, hqp, zero_mul]
      have hpp' : ∀ M, p * (p * M) = p * M := fun _ ↦ by rw [← Matrix.mul_assoc, hp_idem]
      have hqq' : ∀ M, (1 - p) * ((1 - p) * M) = (1 - p) * M := fun _ ↦ by
        rw [← Matrix.mul_assoc, hq2]
      have hCsq : Cmatᴴ * Cmat = Xᴴ * X - Xᴴ * p * X - p * Xᴴ * X - Xᴴ * X * p +
          p * Xᴴ * p * X + Xᴴ * p * X * p + p * Xᴴ * X * p := by
        rw [show Cmatᴴ = p * Xᴴ * p + (1 - p) * Xᴴ * (1 - p) by
          simp only [Cmat, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp_herm.eq, Matrix.mul_assoc],
          add_mul, mul_add, mul_add]
        simp only [Matrix.mul_assoc, hpq', hqp', hpp', hqq', Matrix.mul_zero, add_zero, zero_add]
        noncomm_ring
      change (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ).1 ξ.1 +
          HilbertCStarBimodule.modInner ξ.1 (Lvec ξ).1 -
          alickiGenerator v ω (HilbertCStarBimodule.modInner ξ.1 ξ.1)) -
        (α : ℂ) • HilbertCStarBimodule.modInner ξ.1 ξ.1 = _
      simp only [alickiTuple_modInner, Fin.sum_univ_one]
      rw [LinearMap.congr_fun hLeq (Xᴴ * X), hCsq]
      change (1 / 2 : ℂ) • ((((2 * α : ℝ) : ℂ) • X -
            ((α : ℝ) : ℂ) • (p * X + X * p - (2 : ℂ) • (p * X * p)))ᴴ * X +
          Xᴴ * (((2 * α : ℝ) : ℂ) • X -
            ((α : ℝ) : ℂ) • (p * X + X * p - (2 : ℂ) • (p * X * p))) -
          ((α : ℝ) : ℂ) • (p * (Xᴴ * X) + (Xᴴ * X) * p - (2 : ℂ) • (p * (Xᴴ * X) * p))) -
        (α : ℂ) • (Xᴴ * X) = _
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Complex.star_def, Complex.conj_ofReal, map_ofNat, hp_herm.eq,
        Complex.ofReal_mul, Complex.ofReal_ofNat, map_mul, sub_mul, add_mul, mul_sub, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      ext i k; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hid]; exact (Matrix.posSemidef_conjTranspose_mul_self Cmat).smul
      (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hα.le, (Complex.ofReal_im _).symm⟩)

/-- Commuting projections corollary (Part 1, L1313–1319): QMS generator property. -/
theorem commutingProjections_isQMSGenerator {d : ℕ} (p : Fin d → Matrix ι ι ℂ)
    (hp_herm : ∀ k, (p k).IsHermitian) (hp_idem : ∀ k, p k * p k = p k)
    (α : Fin d → ℝ) (hα : ∀ k, 0 < α k) :
    IsQMSGenerator (commutingProjectionsGenerator p α) := by
  rw [show commutingProjectionsGenerator p α = ∑ k : Fin d,
      alickiGenerator ![((Real.sqrt (α k) : ℝ) : ℂ) • p k] (0 : Fin 1 → ℝ) from
    Finset.sum_congr rfl fun k _ ↦
      smul_projGenerator_eq_alickiGenerator (hp_herm k) (hp_idem k) (hα k)]
  exact sum_alickiGenerator_isQMSGenerator _ (fun _ ↦ 0) (fun _ ↦ 1)
    (fun k j ↦ by fin_cases j; simp [Matrix.conjTranspose_smul, (hp_herm k).eq]) (fun _ _ ↦ by simp)

/-- Commuting projections corollary (Part 2, L1313–1319): tracial symmetry. -/
theorem commutingProjections_isTraciallySymmetric {d : ℕ} (p : Fin d → Matrix ι ι ℂ)
    (hp_herm : ∀ k, (p k).IsHermitian) (hp_idem : ∀ k, p k * p k = p k)
    (α : Fin d → ℝ) (hα : ∀ k, 0 < α k) :
    IsTraciallySymmetric (commutingProjectionsGenerator p α) := by
  rw [isTraciallySymmetric_iff, show commutingProjectionsGenerator p α = ∑ k : Fin d,
      alickiGenerator ![((Real.sqrt (α k) : ℝ) : ℂ) • p k] (0 : Fin 1 → ℝ) from
    Finset.sum_congr rfl fun k _ ↦
      smul_projGenerator_eq_alickiGenerator (hp_herm k) (hp_idem k) (hα k)]
  exact sum_alickiGenerator_isGNSSymmetric Matrix.PosDef.one _ (fun _ ↦ 0) (fun _ ↦ 1)
    (fun k j ↦ by fin_cases j; simp [Matrix.conjTranspose_smul, (hp_herm k).eq])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Commuting projections corollary (Part 3, L1313–1354): lower bound $\min_k \alpha_k$. -/
theorem commutingProjections_hasIntertwiningCurvature {d : ℕ} [NeZero d]
    (p : Fin d → Matrix ι ι ℂ) (hp_herm : ∀ k, (p k).IsHermitian)
    (hp_idem : ∀ k, p k * p k = p k) (hp_comm : ∀ k l, p k * p l = p l * p k)
    (α : Fin d → ℝ) (hα : ∀ k, 0 < α k)
    (C : FirstOrderDiffCalc Matrix.PosDef.one (commutingProjectionsGenerator p α)) :
    HasIntertwiningCurvature C (Finset.univ.inf' Finset.univ_nonempty α) := by
  let v : ∀ k : Fin d, Fin 1 → Matrix ι ι ℂ := fun k ↦ ![((Real.sqrt (α k) : ℝ) : ℂ) • p k]
  let ω : Fin d → Fin 1 → ℝ := fun _ ↦ 0; let inv : Fin d → Equiv.Perm (Fin 1) := fun _ ↦ 1
  have hv_star : ∀ k j, v k (inv k j) = (v k j)ᴴ := fun k j ↦ by
    fin_cases j; simp [v, inv, Matrix.conjTranspose_smul, (hp_herm k).eq]
  have hLk_eq : ∀ k, ((α k : ℝ) : ℂ) • projGenerator (p k) = alickiGenerator (v k) (ω k) :=
    fun k ↦ smul_projGenerator_eq_alickiGenerator (hp_herm k) (hp_idem k) (hα k)
  have hL : ∑ k : Fin d, alickiGenerator (v k) (ω k) = commutingProjectionsGenerator p α :=
    (Finset.sum_congr rfl fun k _ ↦ hLk_eq k).symm
  let Ck : ∀ k, FirstOrderDiffCalc Matrix.PosDef.one (alickiGenerator (v k) (ω k)) := fun k ↦
    alickiSubFODC Matrix.PosDef.one (v k) (ω k) (inv k) (hv_star k)
      (fun _ ↦ by simp [ω]) (fun _ ↦ by simp [ω])
  have hKk : ∀ k, HasIntertwiningCurvature (Ck k) (Finset.univ.inf' Finset.univ_nonempty α) :=
    fun k ↦ hasIntertwiningCurvature_mono
      (alickiGenerator_isQMSGenerator (v k) (ω k) (inv k) (hv_star k) fun _ ↦ by simp [ω])
      (Ck k) (hasIntertwiningCurvature_of_eq (hLk_eq k) ((hLk_eq k).symm ▸ Ck k) (Ck k)
        (singleProjection_hasIntertwiningCurvature (hp_herm k) (hp_idem k) (hα k)
          ((hLk_eq k).symm ▸ Ck k))) (Finset.inf'_le α (Finset.mem_univ k))
  let Csum := hL.symm ▸ C
  exact hasIntertwiningCurvature_of_eq hL Csum C
    (sum_alickiGenerator_hasIntertwiningCurvature Matrix.PosDef.one v ω inv
      (fun _ _ ↦ rfl) hv_star (fun _ _ ↦ by simp [ω]) (fun _ _ ↦ by simp [ω]) (fun k l _ i j ↦ by
        fin_cases i; fin_cases j
        change (((Real.sqrt (α k) : ℝ) : ℂ) • p k) * (((Real.sqrt (α l) : ℝ) : ℂ) • p l) =
          (((Real.sqrt (α l) : ℝ) : ℂ) • p l) * (((Real.sqrt (α k) : ℝ) : ℂ) • p k)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hp_comm k l,
          smul_comm]) Ck hKk Csum)

omit [Nonempty ι] in
/-- Conditional expectation $E_p(A) = p A p + (\mathbf{1} - p) A (\mathbf{1} - p)$. -/
noncomputable def projCondExp (p : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := p * A * p + (1 - p) * A * (1 - p)
  map_add' A B := by simp only [mul_add, add_mul]; abel
  map_smul' c A := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]

omit [Nonempty ι] in
/-- Decomposition $p A + A p - 2 p A p = A - E_p(A)$ (Section 3.2 remark, L1359). -/
lemma projGenerator_eq_sub_projCondExp (p A : Matrix ι ι ℂ) :
    projGenerator p A = A - projCondExp p A := by
  simp only [projGenerator, projCondExp, LinearMap.coe_mk, AddHom.coe_mk, two_smul]; noncomm_ring

omit [Nonempty ι] in
/-- For an orthogonal projection $p$, `projCondExp p` is a conditional expectation. -/
lemma projCondExp_isConditionalExpectation {p : Matrix ι ι ℂ} (hp_herm : p.IsHermitian)
    (hp_idem : p * p = p) : IsConditionalExpectation (projCondExp p) := by
  obtain ⟨hpq, hqp, hq2⟩ := proj_compl_identities hp_idem
  have hLR {Q R : Matrix ι ι ℂ} (hQQ : Q * Q = Q) (hQR : Q * R = 0) (hRQ : R * Q = 0) (X) :
      Q * (Q * X * Q + R * X * R) = Q * X * Q ∧ (Q * X * Q + R * X * R) * Q = Q * X * Q :=
    ⟨by rw [mul_add, ← Matrix.mul_assoc Q _ Q, ← Matrix.mul_assoc Q Q X, hQQ,
          ← Matrix.mul_assoc Q _ R, ← Matrix.mul_assoc Q R X, hQR, zero_mul, zero_mul, add_zero],
     by rw [add_mul, Matrix.mul_assoc (Q * X), hQQ, Matrix.mul_assoc (R * X), hRQ,
          Matrix.mul_zero, add_zero]⟩
  have hpX (X) : p * projCondExp p X = p * X * p ∧ projCondExp p X * p = p * X * p :=
    hLR hp_idem hpq hqp X
  have hqX (X) : (1 - p) * projCondExp p X = (1 - p) * X * (1 - p) ∧
      projCondExp p X * (1 - p) = (1 - p) * X * (1 - p) := by
    change (1 - p) * (p * X * p + _) = _ ∧ (p * X * p + _) * (1 - p) = _
    rw [add_comm (p * X * p)]; exact hLR hq2 hqp hpq X
  refine ⟨by simp only [projCondExp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, hp_idem,
      mul_sub, sub_mul, Matrix.one_mul]; abel, ?_, fun A ↦ ?_, fun A B ↦ ⟨?_, ?_⟩⟩
  · rw [show projCondExp p = sandwichLinearMap p + sandwichLinearMap (1 - p) from LinearMap.ext
      fun A ↦ by simp only [projCondExp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        sandwichLinearMap_apply, hp_herm.eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]]
    exact (isCompletelyPositive_sandwich p).add (isCompletelyPositive_sandwich (1 - p))
  · change p * projCondExp p A * p + (1 - p) * projCondExp p A * (1 - p) = _
    rw [(hpX A).1, Matrix.mul_assoc (p * A), hp_idem, (hqX A).1, Matrix.mul_assoc ((1 - p) * A),
      hq2]; rfl
  · change p * (projCondExp p A * B) * p + (1 - p) * (projCondExp p A * B) * (1 - p) =
      projCondExp p A * (p * B * p + (1 - p) * B * (1 - p))
    rw [← Matrix.mul_assoc p, (hpX A).1, ← Matrix.mul_assoc (1 - p), (hqX A).1, mul_add,
      ← Matrix.mul_assoc _ (p * B), ← Matrix.mul_assoc _ p, (hpX A).2,
      ← Matrix.mul_assoc _ ((1 - p) * B), ← Matrix.mul_assoc _ (1 - p), (hqX A).2]
  · change p * (A * projCondExp p B) * p + (1 - p) * (A * projCondExp p B) * (1 - p) =
      (p * A * p + (1 - p) * A * (1 - p)) * projCondExp p B
    rw [← Matrix.mul_assoc p A, Matrix.mul_assoc (p * A) _ p, (hpX B).2,
      ← Matrix.mul_assoc (1 - p) A, Matrix.mul_assoc ((1 - p) * A) _ (1 - p), (hqX B).2,
      add_mul, Matrix.mul_assoc (p * A) p, (hpX B).1,
      Matrix.mul_assoc ((1 - p) * A) (1 - p), (hqX B).1]

/-- Non-optimality of the Pimsner–Popa dephasing curvature bound (Section 3.2 remark, L1356–1362):
for $p \notin \{0, 1\}$, $pA + Ap - 2pAp = A - E_p(A)$ has intertwining curvature $\ge 1$, while
$C(E_p) = \frac{1}{2} < 1$ gives $\frac{1}{2} + \frac{C(E_p)}{1 + C(E_p)} < 1$. -/
theorem projCondExp_pimsnerPopa_nonoptimal {p : Matrix ι ι ℂ} (hp_herm : p.IsHermitian)
    (hp_idem : p * p = p) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (C : FirstOrderDiffCalc Matrix.PosDef.one (projGenerator p)) :
    HasIntertwiningCurvature C 1 ∧ IsConditionalExpectation (projCondExp p) ∧
    (∀ A, normTrace (projCondExp p A) = normTrace A) ∧ projCondExp p ≠ LinearMap.id ∧
    pimsnerPopaIndex (projCondExp p) = 1 / 2 ∧ pimsnerPopaIndex (projCondExp p) < 1 ∧
    1 / 2 + pimsnerPopaIndex (projCondExp p) / (1 + pimsnerPopaIndex (projCondExp p)) < 1 := by
  have hscale : ((1 : ℝ) : ℂ) • projGenerator p = projGenerator p := by simp
  have h1 : HasIntertwiningCurvature C 1 := hasIntertwiningCurvature_of_eq hscale (hscale.symm ▸ C)
    C (singleProjection_hasIntertwiningCurvature hp_herm hp_idem zero_lt_one (hscale.symm ▸ C))
  have hE := projCondExp_isConditionalExpectation hp_herm hp_idem
  obtain ⟨hpq, hqp, hq2⟩ := proj_compl_identities hp_idem
  have htrE : ∀ A, normTrace (projCondExp p A) = normTrace A := fun A ↦ by
    change normTrace (p * A * p + (1 - p) * A * (1 - p)) = normTrace A
    rw [normTrace_add, normTrace_mul_comm (p * A) p, ← Matrix.mul_assoc, hp_idem,
      normTrace_mul_comm ((1 - p) * A) (1 - p), ← Matrix.mul_assoc, hq2, ← normTrace_add, ← add_mul]
    simp
  have hmul : ∀ {Q : Matrix ι ι ℂ}, Q.IsHermitian → ∀ u w : ι → ℂ,
      Q * Matrix.vecMulVec u (star w) * Q = Matrix.vecMulVec (Q *ᵥ u) (star (Q *ᵥ w)) :=
    fun {Q} hQ u w ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [show Q l j = star (Q j l) from (congrFun (congrFun hQ.eq l) j).symm]; ring
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, p i j ≠ 0 := by
    by_contra h; push Not at h; exact hp0 (Matrix.ext h)
  obtain ⟨i₁, j₁, hij₁⟩ : ∃ i j, (1 - p) i j ≠ 0 := by
    by_contra h; push Not at h; exact (sub_ne_zero.mpr hp1.symm) (Matrix.ext h)
  let u : ι → ℂ := p *ᵥ Pi.single j₀ 1; let w : ι → ℂ := (1 - p) *ᵥ Pi.single j₁ 1
  have hu0 : u i₀ ≠ 0 := by simpa [u, Matrix.mulVec_single] using hij₀
  have hw1 : w i₁ ≠ 0 := by simpa [w, Matrix.mulVec_single] using hij₁
  have hpu : p *ᵥ u = u := by simp only [u, Matrix.mulVec_mulVec, hp_idem]
  have hqw : (1 - p) *ᵥ w = w := by simp only [w, Matrix.mulVec_mulVec, hq2]
  have hpw : p *ᵥ w = 0 := by simp only [w, Matrix.mulVec_mulVec, hpq, Matrix.zero_mulVec]
  have hqu : (1 - p) *ᵥ u = 0 := by simp only [u, Matrix.mulVec_mulVec, hqp, Matrix.zero_mulVec]
  have hq_herm : (1 - p : Matrix ι ι ℂ).IsHermitian := Matrix.isHermitian_one.sub hp_herm
  have hne : projCondExp p ≠ LinearMap.id := fun hid ↦ by
    have hM := LinearMap.congr_fun hid (Matrix.vecMulVec u (star w))
    rw [show projCondExp p (Matrix.vecMulVec u (star w)) = 0 by
      change p * _ * p + (1 - p) * _ * (1 - p) = 0; rw [hmul hp_herm, hmul hq_herm, hpw, hqu]
      ext i j; simp, LinearMap.id_apply] at hM
    have hent := congrFun (congrFun hM i₀) i₁
    simp only [Matrix.zero_apply, Matrix.vecMulVec_apply, Pi.star_apply] at hent
    exact (mul_eq_zero.mp hent.symm).elim hu0 fun h ↦ hw1 (star_eq_zero.mp h)
  have hlow : ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((1 / 2 : ℝ) : ℂ) • A ≤ projCondExp p A :=
    fun A hA ↦ by
      rw [Matrix.le_iff]; let U : Matrix ι ι ℂ := (2 : ℂ) • p - 1
      have hU : Uᴴ = U := by simp [U, hp_herm.eq]
      rw [show projCondExp p A - ((1 / 2 : ℝ) : ℂ) • A = ((1 / 2 : ℝ) : ℂ) • (U * A * Uᴴ) by
        rw [hU]; ext i j; simp only [U, projCondExp, LinearMap.coe_mk, AddHom.coe_mk, sub_mul,
          mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring]
      exact (hA.mul_mul_conjTranspose_same U).smul (Complex.zero_le_real.mpr (by norm_num))
  have hupper : ∀ r : ℝ, (∀ A : Matrix ι ι ℂ, A.PosSemidef → (r : ℂ) • A ≤ projCondExp p A) →
      r ≤ 1 / 2 := fun r hC ↦ by
    let a : ℝ := ∑ i : ι, Complex.normSq (u i); let b : ℝ := ∑ i : ι, Complex.normSq (w i)
    have ha : 0 < a := Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ _, Complex.normSq_pos.mpr hu0⟩
    have hb : 0 < b := Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i₁, Finset.mem_univ _, Complex.normSq_pos.mpr hw1⟩
    have hsq : ∀ x : ι → ℂ, star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := fun x ↦ by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
    have huw : star u ⬝ᵥ w = 0 := by
      rw [← hpu, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hp_herm.eq, hpw, dotProduct_zero]
    have hwu : star w ⬝ᵥ u = 0 := by simpa [dotProduct, mul_comm] using congrArg star huw
    let z : ι → ℂ := u + w; let A : Matrix ι ι ℂ := Matrix.vecMulVec z (star z)
    have hquad : ∀ y x : ι → ℂ,
        star x ⬝ᵥ (Matrix.vecMulVec y (star y) *ᵥ x) = star (star y ⬝ᵥ x) * (star y ⬝ᵥ x) :=
      fun y x ↦ by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
          star_mul', star_star, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hA_psd : A.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; simp [A, Matrix.vecMulVec_apply, mul_comm]) fun x ↦
        hquad z x ▸ star_mul_self_nonneg _
    have hEA : projCondExp p A = Matrix.vecMulVec u (star u) + Matrix.vecMulVec w (star w) := by
      change p * A * p + (1 - p) * A * (1 - p) = _; rw [hmul hp_herm, hmul hq_herm,
        show p *ᵥ z = u by simp [z, Matrix.mulVec_add, hpu, hpw],
        show (1 - p) *ᵥ z = w by simp [z, Matrix.mulVec_add, hqu, hqw]]
    let v : ι → ℂ := (b : ℂ) • u + (a : ℂ) • w
    have hdot (x) : star x ⬝ᵥ v = (b : ℂ) * (star x ⬝ᵥ u) + (a : ℂ) * (star x ⬝ᵥ w) := by
      simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have huv : star u ⬝ᵥ v = ((a * b : ℝ) : ℂ) := by
      rw [hdot, hsq, huw, mul_zero, add_zero, ← Complex.ofReal_mul, mul_comm]
    have hwv : star w ⬝ᵥ v = ((a * b : ℝ) : ℂ) := by
      rw [hdot, hwu, hsq, mul_zero, zero_add, ← Complex.ofReal_mul]
    have hzv : star z ⬝ᵥ v = ((2 * a * b : ℝ) : ℂ) := by
      rw [star_add, add_dotProduct, huv, hwv]; push_cast; ring
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp (hC A hA_psd))).2 v
    rw [Matrix.sub_mulVec, dotProduct_sub, hEA, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, hquad u v, hquad w v, hquad z v, huv, hwv, hzv] at hpsd
    have hre := (Complex.nonneg_iff.mp hpsd).1
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re] at hre
    nlinarith [sq_pos_of_pos (mul_pos ha hb)]
  have hc_eq : pimsnerPopaIndex (projCondExp p) = 1 / 2 := le_antisymm
    ((pimsnerPopaIndex_def _).symm ▸ csSup_le ⟨1 / 2, by norm_num, hlow⟩ fun _ h ↦ hupper _ h.2)
    (le_pimsnerPopaIndex (by norm_num) hlow)
  exact ⟨h1, hE, htrE, hne, hc_eq, by linarith, by rw [hc_eq]; norm_num⟩

end Main

section ConcreteWitness

private def kronLeft (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j ↦ A i.1 j.1 * if i.2 = j.2 then 1 else 0

private def swapMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  M.submatrix Prod.swap Prod.swap

private lemma swapMat_swapMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapMat (swapMat M) = M := rfl
private lemma swapMat_sub (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapMat (A - B) = swapMat A - swapMat B := rfl
private lemma swapMat_smul (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapMat (c • A) = c • swapMat A := rfl
private lemma swapMat_conjTranspose (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapMat Aᴴ = (swapMat A)ᴴ := rfl

private lemma swapMat_mul (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    swapMat (A * B) = swapMat A * swapMat B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [swapMat, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.mul_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma kronLeft_mul_mat (A : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
    (kronLeft A * X) i j = A i.1 0 * X (0, i.2) j + A i.1 1 * X (1, i.2) j := by
  rcases i with ⟨i1, i2⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronLeft, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i2 <;> simp

private lemma mat_mul_kronLeft (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
    (X * kronLeft A) i j = X i (0, j.2) * A 0 j.1 + X i (1, j.2) * A 1 j.1 := by
  rcases j with ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronLeft, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases j2 <;> simp

private lemma kronLeft_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLeft A * kronLeft B = kronLeft (A * B) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; rw [kronLeft_mul_mat]
  fin_cases i2 <;> fin_cases j2 <;> simp [kronLeft, Matrix.mul_apply, Fin.sum_univ_two]

private lemma kronLeft_mul_swapMat (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLeft A * swapMat (kronLeft B) = swapMat (kronLeft B) * kronLeft A := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; rw [kronLeft_mul_mat, mat_mul_kronLeft]
  simp only [swapMat, Matrix.submatrix_apply, Prod.swap_prod_mk, kronLeft, Matrix.of_apply]
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> simp <;> ring

private lemma kronLeft_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronLeft A)ᴴ = kronLeft Aᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i2 <;> fin_cases j2 <;> simp [kronLeft, Matrix.conjTranspose_apply]

private lemma kronLeft_single_mul (a b : Fin 2)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
    (kronLeft (Matrix.single a b 1) * X) i j = if i.1 = a then X (b, i.2) j else 0 := by
  rcases i with ⟨i1, i2⟩
  rw [kronLeft_mul_mat]; fin_cases a <;> fin_cases b <;> fin_cases i1 <;> simp

private lemma mul_kronLeft_single (a b : Fin 2)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
    (X * kronLeft (Matrix.single a b 1)) i j = if j.1 = b then X i (a, j.2) else 0 := by
  rcases j with ⟨j1, j2⟩
  rw [mat_mul_kronLeft]; fin_cases a <;> fin_cases b <;> fin_cases j1 <;> simp

private lemma kronLeft_single_sandwich (a b : Fin 2)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
    (kronLeft (Matrix.single a b 1) * X * kronLeft (Matrix.single b a 1)) i j =
      if i.1 = a ∧ j.1 = a then X (b, i.2) (b, j.2) else 0 := by
  rw [mul_kronLeft_single, kronLeft_single_mul]; split_ifs <;> simp_all

private noncomputable def depE0 :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun X := Matrix.of fun i j ↦
    if i.1 = j.1 then
      ((1 / (1 + Real.exp 1) : ℝ) : ℂ) * X (0, i.2) (0, j.2) +
        ((Real.exp 1 / (1 + Real.exp 1) : ℝ) : ℂ) * X (1, i.2) (1, j.2)
    else 0
  map_add' X Y := by
    ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp; ring
  map_smul' c X := by
    ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp; ring

private noncomputable def depE1 :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun X := swapMat (depE0 (swapMat X))
  map_add' X Y := by change swapMat (depE0 (swapMat X + swapMat Y)) = _; rw [map_add]; rfl
  map_smul' c X := by change swapMat (depE0 (c • swapMat X)) = _; rw [map_smul]; rfl

private lemma depE0_posSemidef {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.PosSemidef) : (depE0 M).PosSemidef := by
  let U : Fin 2 → Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun r a ↦ kronLeft (Matrix.single r a 1)
  have hterm : ∀ r a : Fin 2, ∀ i j : Fin 2 × Fin 2,
      (U r a * M * (U r a)ᴴ) i j =
        if i.1 = r ∧ j.1 = r then M (a, i.2) (a, j.2) else 0 := fun r a i j ↦ by
    rw [kronLeft_conjTranspose, Matrix.conjTranspose_single, star_one]
    exact kronLeft_single_sandwich r a M i j
  have heq : depE0 M =
      ((1 / (1 + Real.exp 1) : ℝ) : ℂ) • (U 0 0 * M * (U 0 0)ᴴ + U 1 0 * M * (U 1 0)ᴴ) +
      ((Real.exp 1 / (1 + Real.exp 1) : ℝ) : ℂ) •
        (U 0 1 * M * (U 0 1)ᴴ + U 1 1 * M * (U 1 1)ᴴ) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [depE0, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hterm]
    fin_cases i1 <;> fin_cases j1 <;> simp
  rw [heq]
  exact (((hM.mul_mul_conjTranspose_same (U 0 0)).add
      (hM.mul_mul_conjTranspose_same (U 1 0))).smul (Complex.zero_le_real.mpr (by positivity))).add
    (((hM.mul_mul_conjTranspose_same (U 0 1)).add
      (hM.mul_mul_conjTranspose_same (U 1 1))).smul (Complex.zero_le_real.mpr (by positivity)))

private lemma depE0_idem_and_mul (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depE0 (depE0 A) = depE0 A ∧ depE0 ((depE0 A)ᴴ * depE0 A) = (depE0 A)ᴴ * depE0 A := by
  have hsum : (1 / (1 + Real.exp 1) : ℂ) + (Real.exp 1 : ℂ) / (1 + Real.exp 1) = 1 := by
    have hne : (1 + Real.exp 1 : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < 1 + Real.exp 1 by positivity).ne'
    field_simp [hne]
  have hfix : ∀ Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ i j : Fin 2 × Fin 2, Z i j = if i.1 = j.1 then Z (0, i.2) (0, j.2) else 0) →
      (∀ a b : Fin 2, Z (1, a) (1, b) = Z (0, a) (0, b)) →
      depE0 Z = Z := fun Z hZ hZ01 ↦ by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩; rw [hZ (i1, i2) (j1, j2)]
    simp only [depE0, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_add]
    split_ifs with h
    · rw [hZ01 i2 j2, ← add_mul, hsum, one_mul]
    · rfl
  refine ⟨hfix _ (fun ⟨i1, i2⟩ ⟨j1, j2⟩ ↦ by fin_cases i1 <;> fin_cases j1 <;> simp [depE0])
      (fun a b ↦ by simp [depE0]),
    hfix _ (fun ⟨i1, i2⟩ ⟨j1, j2⟩ ↦ ?_) (fun a b ↦ ?_)⟩
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, depE0,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    fin_cases i1 <;> fin_cases j1 <;> simp [Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, depE0,
      Fin.sum_univ_two]

private lemma depE1_posSemidef {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.PosSemidef) : (depE1 M).PosSemidef :=
  (depE0_posSemidef (hM.submatrix Prod.swap)).submatrix Prod.swap

private lemma depE1_idem_and_mul (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depE1 (depE1 A) = depE1 A ∧ depE1 ((depE1 A)ᴴ * depE1 A) = (depE1 A)ᴴ * depE1 A := by
  obtain ⟨h1, h2⟩ := depE0_idem_and_mul (swapMat A)
  refine ⟨congrArg swapMat h1, ?_⟩
  change swapMat (depE0 (swapMat ((swapMat (depE0 (swapMat A)))ᴴ * swapMat (depE0 (swapMat A))))) =
    (swapMat (depE0 (swapMat A)))ᴴ * swapMat (depE0 (swapMat A))
  rw [← swapMat_conjTranspose, ← swapMat_mul, swapMat_swapMat, h2, swapMat_mul]

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule in
private lemma dephasing_component_hasIntertwiningCurvature
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.PosDef)
    {L E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hL_gen : IsQMSGenerator L) {c : ℝ} (hc : 0 < c)
    (hL_eq : ∀ X, L X = (c : ℂ) • (X - E X))
    (hE_psd : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, M.PosSemidef → (E M).PosSemidef)
    (hE_idem : ∀ A, E (E A) = E A ∧ E ((E A)ᴴ * E A) = (E A)ᴴ * E A)
    (C : FirstOrderDiffCalc.{0, 0} hσ L) : HasIntertwiningCurvature C (c / 2) := by
  rw [hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V C hL_gen (c / 2)]
  have hLE : ∀ A, L (E A) = 0 := fun A ↦ by rw [hL_eq, (hE_idem A).1, sub_self, smul_zero]
  have hLEE (A) : L ((E A)ᴴ * E A) = 0 := by rw [hL_eq, (hE_idem A).2, sub_self, smul_zero]
  refine ⟨(c : ℂ) • LinearMap.id, fun A ↦ ?_, fun ξ ↦ ?_, fun s ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have hpart0 : C.partialMap (E A) = 0 := by
      rw [← HilbertCStarBimodule.modInner_self_eq_zero_iff (F := C.F), C.modInner_partialMap,
        carreDuChamp_def, hLE A, Matrix.conjTranspose_zero, Matrix.zero_mul, hLEE A]; simp
    rw [hL_eq A, map_smul, map_sub, hpart0, sub_zero, LinearMap.smul_apply, LinearMap.id_apply]
  · change C.J ((c : ℂ) • ξ) = (c : ℂ) • C.J ξ; rw [map_smulₛₗ, Complex.conj_ofReal]
  · simp
  · let M := HilbertCStarBimodule.modInner ξ ξ
    change ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner ((c : ℂ) • ξ) ξ +
        HilbertCStarBimodule.modInner ξ ((c : ℂ) • ξ) - L M) -
      ((c / 2 : ℝ) : ℂ) • M).PosSemidef
    rw [HilbertCStarBimodule.modInner_smul_left, HilbertCStarBimodule.modInner_smul_right,
      Complex.star_def, Complex.conj_ofReal, hL_eq M]
    have heq : (1 / 2 : ℂ) • ((c : ℂ) • M + (c : ℂ) • M - (c : ℂ) • (M - E M)) -
        ((c / 2 : ℝ) : ℂ) • M = ((c / 2 : ℝ) : ℂ) • E M := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]; exact (hE_psd M (HilbertCStarBimodule.modInner_self_posSemidef ξ)).smul
      (Complex.zero_le_real.mpr (half_pos hc).le)

private noncomputable def witnessγ : ℝ :=
  Real.sqrt ((Real.exp (1 / 2 : ℝ) + Real.exp (-1 / 2 : ℝ)) / 4)
private noncomputable def witnessV0 : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![kronLeft (Matrix.single 0 1 1), kronLeft (Matrix.single 1 0 1),
    (witnessγ : ℂ) • kronLeft (Matrix.diagonal ![(1 : ℂ), -1])]
private def witnessω0 : Fin 3 → ℝ := ![1, -1, 0]
private noncomputable def witnessC : ℝ :=
  2 * (Real.exp (1 / 2 : ℝ) + Real.exp (-1 / 2 : ℝ))

private lemma alicki_single_term (a b : Fin 2) (r : ℝ)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let v := kronLeft (Matrix.single a b 1)
    (((Real.exp (-r / 2) : ℝ) : ℂ) • vᴴ * (v * X - X * v) -
      ((Real.exp (r / 2) : ℝ) : ℂ) • (v * X - X * v) * vᴴ) =
      ((Real.exp (-r / 2) : ℝ) : ℂ) • (kronLeft (Matrix.single b b 1) * X -
        kronLeft (Matrix.single b a 1) * X * kronLeft (Matrix.single a b 1)) -
      ((Real.exp (r / 2) : ℝ) : ℂ) • (kronLeft (Matrix.single a b 1) * X *
        kronLeft (Matrix.single b a 1) - X * kronLeft (Matrix.single a a 1)) := by
  intro v
  have hvh : vᴴ = kronLeft (Matrix.single b a 1) := by
    simp [v, kronLeft_conjTranspose, Matrix.conjTranspose_single]
  rw [Matrix.smul_mul, Matrix.smul_mul, hvh]
  simp only [v, mul_sub, sub_mul, ← Matrix.mul_assoc, kronLeft_mul,
    Matrix.single_mul_single_same, mul_one]
  simp only [Matrix.mul_assoc, kronLeft_mul, Matrix.single_mul_single_same, mul_one]

private lemma alicki_kronLeft_eq_dephasing :
    alickiGenerator witnessV0 witnessω0 = (witnessC : ℂ) • (LinearMap.id - depE0) := by
  have hexp_pos : Real.exp (1 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have hexp_neg : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
  have hc1 : witnessC * (Real.exp 1 / (1 + Real.exp 1)) = 2 * Real.exp (1 / 2 : ℝ) := by
    dsimp [witnessC]; rw [hexp1, hexp_neg]; field_simp [hexp_pos]; ring
  have hc0 : witnessC * (1 / (1 + Real.exp 1)) = 2 * Real.exp (-1 / 2 : ℝ) := by
    dsimp [witnessC]; rw [hexp1, hexp_neg]; field_simp [hexp_pos]; ring
  have hγ2 : witnessγ * witnessγ = (Real.exp (1 / 2 : ℝ) + Real.exp (-1 / 2 : ℝ)) / 4 :=
    Real.mul_self_sqrt (by positivity)
  have h4 : (4 : ℂ) * ((witnessγ : ℂ) * (witnessγ : ℂ)) =
      (Real.exp (1 / 2 : ℝ) : ℂ) + (Real.exp (-1 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [hγ2] :
      4 * (witnessγ * witnessγ) = Real.exp (1 / 2 : ℝ) + Real.exp (-1 / 2 : ℝ))
  have hc1C : (witnessC : ℂ) * ((Real.exp 1 / (1 + Real.exp 1) : ℝ) : ℂ) =
      2 * (Real.exp (1 / 2 : ℝ) : ℂ) := by exact_mod_cast hc1
  have hc0C : (witnessC : ℂ) * ((1 / (1 + Real.exp 1) : ℝ) : ℂ) =
      2 * (Real.exp (-1 / 2 : ℝ) : ℂ) := by exact_mod_cast hc0
  have hsumC : ((1 / (1 + Real.exp 1) : ℝ) : ℂ) +
      ((Real.exp 1 / (1 + Real.exp 1) : ℝ) : ℂ) = 1 := by
    have hpos : 0 < 1 + Real.exp 1 := by positivity
    exact_mod_cast (by field_simp [hpos.ne'] :
      1 / (1 + Real.exp 1) + Real.exp 1 / (1 + Real.exp 1) = 1)
  let Z := kronLeft (Matrix.diagonal ![(1 : ℂ), -1])
  have hZ_herm : Zᴴ = Z := by
    rw [kronLeft_conjTranspose, Matrix.diagonal_conjTranspose]; congr 2; ext k; fin_cases k <;> simp
  have hZ_sq : Z * Z = 1 := by
    rw [kronLeft_mul]; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
      simp [kronLeft, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ_mul : ∀ (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2),
      (Z * X * Z) i j = if i.1 = j.1 then X i j else -X i j := fun X ⟨i1, i2⟩ ⟨j1, j2⟩ ↦ by
    rw [mat_mul_kronLeft, kronLeft_mul_mat,
      kronLeft_mul_mat]; fin_cases i1 <;> fin_cases j1 <;> simp
  refine LinearMap.ext fun X ↦ Matrix.ext fun ⟨i1, i2⟩ ⟨j1, j2⟩ ↦ ?_
  have ht2 : (((Real.exp (-witnessω0 2 / 2) : ℝ) : ℂ) • (witnessV0 2)ᴴ *
        (witnessV0 2 * X - X * witnessV0 2) -
      ((Real.exp (witnessω0 2 / 2) : ℝ) : ℂ) •
        (witnessV0 2 * X - X * witnessV0 2) * (witnessV0 2)ᴴ) =
      ((2 : ℂ) * ((witnessγ : ℂ) * (witnessγ : ℂ))) • (X - Z * X * Z) := by
    have hv2s : (witnessV0 2)ᴴ = (witnessγ : ℂ) • Z := by
      change ((witnessγ : ℂ) • Z)ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hZ_herm]
    simp only [witnessω0, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_zero,
      zero_div, Real.exp_zero, Complex.ofReal_one, one_smul, hv2s]
    change ((witnessγ : ℂ) • Z) * (((witnessγ : ℂ) • Z) * X - X * ((witnessγ : ℂ) • Z)) -
      (((witnessγ : ℂ) • Z) * X - X * ((witnessγ : ℂ) • Z)) * ((witnessγ : ℂ) • Z) = _
    have halg : ((witnessγ : ℂ) • Z) * (((witnessγ : ℂ) • Z) * X - X * ((witnessγ : ℂ) • Z)) -
        (((witnessγ : ℂ) • Z) * X - X * ((witnessγ : ℂ) • Z)) * ((witnessγ : ℂ) • Z) =
        ((witnessγ : ℂ) * (witnessγ : ℂ)) •
          (Z * Z * X + X * (Z * Z) - (2 : ℂ) • (Z * X * Z)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
      congr 1; rw [two_smul]; noncomm_ring
    rw [halg, hZ_sq, Matrix.one_mul, Matrix.mul_one, two_smul,
      show X + X - (Z * X * Z + Z * X * Z) = (2 : ℂ) • (X - Z * X * Z) by
        rw [two_smul]; abel, smul_smul, mul_comm]
  have ht0 := alicki_single_term 0 1 1 X
  have ht1 := alicki_single_term 1 0 (-1) X; simp only [neg_neg] at ht1
  rw [alickiGenerator_apply, Fin.sum_univ_three]
  rw [show witnessV0 0 = kronLeft (Matrix.single 0 1 1) from rfl,
    show witnessV0 1 = kronLeft (Matrix.single 1 0 1) from rfl,
    show witnessω0 0 = 1 from rfl, show witnessω0 1 = -1 from rfl, neg_neg, ht0, ht1, ht2]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    kronLeft_single_mul, mul_kronLeft_single, hZ_mul,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, depE0, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply]
  fin_cases i1 <;> fin_cases j1 <;>
    simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
  · linear_combination -(X (0, i2) (0, j2) - X (1, i2) (1, j2)) * hc1C +
      (witnessC : ℂ) * X (0, i2) (0, j2) * hsumC
  · dsimp [witnessC]; simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination X (0, i2) (1, j2) * h4
  · dsimp [witnessC]; simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination X (1, i2) (0, j2) * h4
  · linear_combination -(X (1, i2) (1, j2) - X (0, i2) (0, j2)) * hc0C +
      (witnessC : ℂ) * X (1, i2) (1, j2) * hsumC

private lemma swapMat_alickiSummand (a b : ℂ) (A X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    a • (swapMat A)ᴴ * (swapMat A * X - X * swapMat A) -
      b • (swapMat A * X - X * swapMat A) * (swapMat A)ᴴ =
    swapMat (a • Aᴴ * (A * swapMat X - swapMat X * A) -
      b • (A * swapMat X - swapMat X * A) * Aᴴ) := by
  simp only [swapMat_sub, swapMat_smul, swapMat_mul, swapMat_conjTranspose, swapMat_swapMat]

private lemma alicki_kronRight_eq_dephasing :
    alickiGenerator (fun j ↦ swapMat (witnessV0 j)) witnessω0 =
      (witnessC : ℂ) • (LinearMap.id - depE1) := by
  refine LinearMap.ext fun X ↦ ?_
  have hswap : alickiGenerator (fun j ↦ swapMat (witnessV0 j)) witnessω0 X =
      swapMat (alickiGenerator witnessV0 witnessω0 (swapMat X)) := by
    rw [alickiGenerator_apply, alickiGenerator_apply]
    simp only [swapMat_alickiSummand]; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.sum_apply, swapMat, Matrix.submatrix_apply, Prod.swap_prod_mk]
  rw [hswap, alicki_kronLeft_eq_dephasing]; rfl

private noncomputable def witnessDσ (x : Fin 2 × Fin 2) : ℝ :=
  (if x.1 = 0 then 1 else Real.exp 1) * (if x.2 = 0 then 1 else Real.exp 1)
private lemma witnessDσ_pos (x : Fin 2 × Fin 2) : 0 < witnessDσ x :=
  mul_pos (by split_ifs <;> positivity) (by split_ifs <;> positivity)
private noncomputable def witnessσ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun x ↦ (witnessDσ x : ℂ)
private lemma witnessσ_posDef : witnessσ.PosDef :=
  Matrix.PosDef.diagonal fun x ↦ Complex.zero_lt_real.mpr (witnessDσ_pos x)

private lemma witnessσ_nonscalar (c : ℂ) :
    witnessσ ≠ c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := fun hc ↦ by
  have h00 := congrFun (congrFun hc (0, 0)) (0, 0)
  have h10 := congrFun (congrFun hc (1, 0)) (1, 0)
  simp only [witnessσ, witnessDσ, Matrix.diagonal_apply_eq, ↓reduceIte, mul_one,
    Complex.ofReal_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    one_ne_zero] at h00 h10
  exact (by exact_mod_cast (Real.one_lt_exp_iff.mpr zero_lt_one).ne' : (Real.exp 1 : ℂ) ≠ 1)
    (h10.trans h00.symm)

private lemma witnessσ_inv :
    witnessσ⁻¹ = Matrix.diagonal fun x ↦ ((witnessDσ x : ℂ)⁻¹) := Matrix.inv_eq_right_inv (by
  dsimp only [witnessσ]; rw [Matrix.diagonal_mul_diagonal]
  ext x y; by_cases hxy : x = y
  · subst hxy; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (witnessDσ_pos x).ne')]
  · simp [hxy])

private lemma swapMat_diagonal_witness (g : ℝ → ℂ) :
    swapMat (Matrix.diagonal fun x : Fin 2 × Fin 2 ↦ g (witnessDσ x)) =
      Matrix.diagonal fun x ↦ g (witnessDσ x) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; by_cases h : i1 = j1 ∧ i2 = j2
  · rcases h with ⟨rfl, rfl⟩
    simp only [swapMat, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.diagonal_apply_eq,
      witnessDσ, mul_comm]
  · simp [swapMat, Prod.ext_iff, h, and_comm]

private lemma witnessV0_inj : Function.Injective witnessV0 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact False.elim (by simpa [witnessV0, kronLeft] using congrFun (congrFun hij (0, 0)) (1, 0))
    | exact False.elim (by simpa [witnessV0, kronLeft] using congrFun (congrFun hij (1, 0)) (0, 0))

private lemma witnessV0_star (j : Fin 3) :
    (witnessV0 j)ᴴ = witnessV0 (Equiv.swap 0 1 j) := by
  fin_cases j
  · simp [witnessV0, kronLeft_conjTranspose, Matrix.conjTranspose_single]
  · simp [witnessV0, kronLeft_conjTranspose, Matrix.conjTranspose_single]
  · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    change ((witnessγ : ℂ) • kronLeft (Matrix.diagonal ![(1 : ℂ), -1]))ᴴ =
      (witnessγ : ℂ) • kronLeft (Matrix.diagonal ![(1 : ℂ), -1])
    have hst : star ![(1 : ℂ), -1] = ![1, -1] := by ext k; fin_cases k <;> simp
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      kronLeft_conjTranspose, Matrix.diagonal_conjTranspose, hst]

private lemma witnessV0_ne (j : Fin 3) : witnessV0 j ≠ 0 := fun h ↦ by
  have hγ_pos : 0 < witnessγ := Real.sqrt_pos.mpr (by positivity)
  fin_cases j
  · have h0 := congrFun (congrFun h (0, 0)) (1, 0); simp [witnessV0, kronLeft] at h0
  · have h0 := congrFun (congrFun h (1, 0)) (0, 0); simp [witnessV0, kronLeft] at h0
  · exact hγ_pos.ne' (by simpa [witnessV0, kronLeft] using congrFun (congrFun h (0, 0)) (0, 0))

private lemma witnessσ_mod0 (j : Fin 3) :
    witnessσ * witnessV0 j * witnessσ⁻¹ =
      ((Real.exp (-witnessω0 j) : ℝ) : ℂ) • witnessV0 j := by
  fin_cases j
  · rw [witnessσ_inv]; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [witnessσ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
      simp [witnessV0, witnessω0, witnessDσ, kronLeft, Real.exp_neg]
  · rw [witnessσ_inv]; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [witnessσ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
      simp [witnessV0, witnessω0, witnessDσ, kronLeft]
  · change witnessσ * witnessV0 2 * witnessσ⁻¹ =
      ((Real.exp (-witnessω0 2) : ℝ) : ℂ) • witnessV0 2
    have hdiag : witnessV0 2 = Matrix.diagonal fun x : Fin 2 × Fin 2 ↦
        (witnessγ : ℂ) * ![(1 : ℂ), -1] x.1 := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
        simp [witnessV0, kronLeft]
    rw [hdiag, witnessσ_inv, witnessσ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext x y; by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        mul_right_comm, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (witnessDσ_pos x).ne'),
        one_mul]
      simp [witnessω0]
    · simp [hxy]

private lemma witnessV0_comm_swap (i j : Fin 3) :
    witnessV0 i * swapMat (witnessV0 j) = swapMat (witnessV0 j) * witnessV0 i := by
  have hform : ∀ k : Fin 3, ∃ (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      witnessV0 k = c • kronLeft A := fun k ↦ by
    fin_cases k
    · exact ⟨1, Matrix.single 0 1 1, (one_smul ℂ _).symm⟩
    · exact ⟨1, Matrix.single 1 0 1, (one_smul ℂ _).symm⟩
    · exact ⟨witnessγ, Matrix.diagonal ![(1 : ℂ), -1], rfl⟩
  obtain ⟨c₁, A, hA⟩ := hform i; obtain ⟨c₂, B, hB⟩ := hform j
  rw [hA, hB, swapMat_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, kronLeft_mul_swapMat]

/-- Unconditional Section 3.2 non-vacuity witness on $M_4(\mathbb{C})$ (`Fin 2 × Fin 2`):
nontrivial commuting orthogonal projections `p 0, p 1` with `α = ![2, 3]` witness
`commutingProjections_hasIntertwiningCurvature` and `projCondExp_pimsnerPopa_nonoptimal`;
non-scalar `σ` and $m = 2$ commuting jump families with `ω ≠ 0` witness all
`sum_alickiGenerator_*_of_range_eq` theorems with `K > 0`. -/
theorem commutingProjections_and_veryCommuting_nonvacuous :
    ∃ (p : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (α : Fin 2 → ℝ)
      (C_proj : FirstOrderDiffCalc.{0, 0} Matrix.PosDef.one (commutingProjectionsGenerator p α))
      (C_single : FirstOrderDiffCalc.{0, 0} Matrix.PosDef.one (projGenerator (p 0)))
      (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.PosDef)
      (d : Fin 2 → ℕ) (v : ∀ k, Fin (d k) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (ω : ∀ k, Fin (d k) → ℝ) (K : ℝ)
      (Ck : ∀ k, FirstOrderDiffCalc.{0, 0} hσ (alickiGenerator (v k) (ω k)))
      (C_sum : FirstOrderDiffCalc.{0, 0} hσ (∑ k : Fin 2, alickiGenerator (v k) (ω k))),
      (∀ k, (p k).IsHermitian) ∧ (∀ k, p k * p k = p k) ∧ (∀ k l, p k * p l = p l * p k) ∧
      (∀ k, 0 < α k) ∧ p 0 ≠ 0 ∧ p 0 ≠ 1 ∧ p 1 ≠ 0 ∧ p 1 ≠ 1 ∧ p 0 ≠ p 1 ∧
      0 < Finset.univ.inf' Finset.univ_nonempty α ∧
      HasIntertwiningCurvature C_proj (Finset.univ.inf' Finset.univ_nonempty α) ∧
      (HasIntertwiningCurvature C_single 1 ∧ projCondExp (p 0) ≠ LinearMap.id ∧
        let c := sSup {r : ℝ | 0 ≤ r ∧ ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          A.PosSemidef → (r : ℂ) • A ≤ projCondExp (p 0) A}
        c = 1 / 2 ∧ c < 1 ∧ 1 / 2 + c / (1 + c) < 1) ∧
      (∀ c : ℂ, σ ≠ c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∧
      (∃ k j, ω k j ≠ 0) ∧
      (∀ k, Function.Injective (v k)) ∧
      (∀ k, Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ)) ∧
      (∀ k j, v k j ≠ 0) ∧
      (∀ k j, σ * v k j * σ⁻¹ = ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j) ∧
      (∀ k l, k ≠ l → ∀ i j, v k i * v l j = v l j * v k i) ∧
      0 < K ∧ (∀ k, HasIntertwiningCurvature (Ck k) K) ∧
      IsQMSGenerator (∑ k : Fin 2, alickiGenerator (v k) (ω k)) ∧
      IsGNSSymmetric σ (∑ k : Fin 2, alickiGenerator (v k) (ω k)) ∧
      HasIntertwiningCurvature C_sum K := by
  let p0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := kronLeft (Matrix.single 0 0 1)
  let p : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ![p0, swapMat p0]
  let α : Fin 2 → ℝ := ![2, 3]
  have hp0_herm : p0.IsHermitian := by
    rw [Matrix.IsHermitian, show p0 = kronLeft (Matrix.single 0 0 1) from rfl,
      kronLeft_conjTranspose, Matrix.conjTranspose_single]; simp
  have hp0_idem : p0 * p0 = p0 := by
    rw [show p0 = kronLeft (Matrix.single 0 0 1) from rfl, kronLeft_mul,
      Matrix.single_mul_single_same]; simp
  have hp_herm : ∀ k, (p k).IsHermitian :=
    fun k ↦ by fin_cases k <;> first | exact hp0_herm | exact congrArg swapMat hp0_herm.eq
  have hp_idem : ∀ k, p k * p k = p k := fun k ↦ by
    fin_cases k <;>
      first | exact hp0_idem | exact (swapMat_mul p0 p0).symm.trans (congrArg swapMat hp0_idem)
  have hp_comm : ∀ k l, p k * p l = p l * p k := fun k l ↦ by
    fin_cases k <;> fin_cases l <;>
      first | rfl | exact kronLeft_mul_swapMat _ _ | exact (kronLeft_mul_swapMat _ _).symm
  have hα : ∀ k, 0 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hp0_ne0 : p 0 ≠ 0 :=
    fun h ↦ by simpa [p, p0, kronLeft] using congrFun (congrFun h (0, 0)) (0, 0)
  have hp0_ne1 : p 0 ≠ 1 :=
    fun h ↦ by simpa [p, p0, kronLeft] using congrFun (congrFun h (1, 0)) (1, 0)
  have hp1_ne0 : p 1 ≠ 0 :=
    fun h ↦ by simpa [p, p0, swapMat, kronLeft] using congrFun (congrFun h (0, 0)) (0, 0)
  have hp1_ne1 : p 1 ≠ 1 :=
    fun h ↦ by simpa [p, p0, swapMat, kronLeft] using congrFun (congrFun h (0, 1)) (0, 1)
  have hp01_ne : p 0 ≠ p 1 :=
    fun h ↦ by simpa [p, p0, swapMat, kronLeft] using congrFun (congrFun h (0, 1)) (0, 1)
  obtain ⟨C_proj⟩ := exists_firstOrderDiffCalc Matrix.PosDef.one
    (commutingProjections_isQMSGenerator p hp_herm hp_idem α hα)
    ((isTraciallySymmetric_iff _).mp
      (commutingProjections_isTraciallySymmetric p hp_herm hp_idem α hα))
  have hp0_eq : projGenerator (p 0) = commutingProjectionsGenerator ![p 0] ![1] := by
    simp [commutingProjectionsGenerator]
  have h1h : ∀ i : Fin 1, (![p 0] i).IsHermitian := fun i ↦ by fin_cases i; exact hp_herm 0
  have h1i : ∀ i : Fin 1, ![p 0] i * ![p 0] i = ![p 0] i := fun i ↦ by fin_cases i; exact hp_idem 0
  have h1a : ∀ i : Fin 1, (0 : ℝ) < ![1] i := fun i ↦ by fin_cases i; exact zero_lt_one
  have hp1_gen : IsQMSGenerator (projGenerator (p 0)) := by
    rw [hp0_eq]; exact commutingProjections_isQMSGenerator ![p 0] h1h h1i ![1] h1a
  have hp1_sym : IsGNSSymmetric (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (projGenerator (p 0)) := by
    rw [hp0_eq, ← isTraciallySymmetric_iff]
    exact commutingProjections_isTraciallySymmetric ![p 0] h1h h1i ![1] h1a
  obtain ⟨C_single⟩ := exists_firstOrderDiffCalc Matrix.PosDef.one hp1_gen hp1_sym
  have hpp := projCondExp_pimsnerPopa_nonoptimal (hp_herm 0) (hp_idem 0) hp0_ne0 hp0_ne1 C_single
  let d : Fin 2 → ℕ := fun _ ↦ 3
  let v : ∀ k, Fin (d k) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun k ↦
    match k with | 0 => witnessV0 | 1 => fun j ↦ swapMat (witnessV0 j)
  let ω : ∀ k, Fin (d k) → ℝ := fun _ ↦ witnessω0
  have hv_inj : ∀ k, Function.Injective (v k) := fun k i j hij ↦ by
    fin_cases k <;> first | exact witnessV0_inj hij | exact witnessV0_inj (congrArg swapMat hij)
  have hv_range : ∀ k, Set.range (v k) = Set.range (fun j ↦ (v k j)ᴴ) := fun k ↦ by
    have hstar : ∀ j : Fin 3, (v k j)ᴴ = v k (Equiv.swap 0 1 j) := fun j ↦ by
      fin_cases k <;> first | exact witnessV0_star j | exact congrArg swapMat (witnessV0_star j)
    ext M; constructor <;> rintro ⟨j, rfl⟩
    · exact ⟨Equiv.swap 0 1 j, by dsimp only; rw [hstar, Equiv.swap_apply_self]⟩
    · exact ⟨Equiv.swap 0 1 j, (hstar j).symm⟩
  have hv_ne : ∀ k j, v k j ≠ 0 := fun k j h ↦ by
    fin_cases k <;> first | exact witnessV0_ne j h | exact witnessV0_ne j (congrArg swapMat h)
  have hmod : ∀ k j, witnessσ * v k j * witnessσ⁻¹ =
      ((Real.exp (-ω k j) : ℝ) : ℂ) • v k j := fun k j ↦ by
    fin_cases k
    · exact witnessσ_mod0 j
    · change witnessσ * swapMat (witnessV0 j) * witnessσ⁻¹ =
        ((Real.exp (-witnessω0 j) : ℝ) : ℂ) • swapMat (witnessV0 j)
      have h1 : swapMat witnessσ = witnessσ := swapMat_diagonal_witness Complex.ofReal
      have h2 : swapMat witnessσ⁻¹ = witnessσ⁻¹ := by
        rw [witnessσ_inv]; exact swapMat_diagonal_witness fun r ↦ (r : ℂ)⁻¹
      nth_rw 1 [← h1]; rw [← h2, ← swapMat_mul, ← swapMat_mul, witnessσ_mod0 j]; rfl
  have hcomm : ∀ k l, k ≠ l → ∀ i j, v k i * v l j = v l j * v k i := fun k l hkl i j ↦ by
    fin_cases k <;> fin_cases l <;>
      first | exact absurd rfl hkl | exact witnessV0_comm_swap i j |
        exact (witnessV0_comm_swap j i).symm
  let inv (k) := alickiInvOfRangeEq (v k) (hv_inj k) (hv_range k)
  have hv_star (k j) := alickiInvOfRangeEq_apply (v k) (hv_inj k) (hv_range k) j
  have hω_neg : ∀ k j, ω k (inv k j) = -ω k j :=
    fun k ↦ alicki_omega_neg_of_mod witnessσ_posDef (v k) (ω k) (inv k) (hv_ne k)
      (hv_star k) (hmod k)
  have hk_gen (k) := alickiGenerator_isQMSGenerator (v k) (ω k) (inv k) (hv_star k) (hω_neg k)
  have hk_sym (k) := alickiGenerator_isGNSSymmetric witnessσ_posDef (v k) (ω k) (inv k)
    (hv_star k) (hω_neg k) (hmod k)
  obtain ⟨Ck0⟩ := exists_firstOrderDiffCalc witnessσ_posDef (hk_gen 0) (hk_sym 0)
  obtain ⟨Ck1⟩ := exists_firstOrderDiffCalc witnessσ_posDef (hk_gen 1) (hk_sym 1)
  let Ck : ∀ k : Fin 2, FirstOrderDiffCalc.{0, 0} witnessσ_posDef
      (alickiGenerator (v k) (ω k)) := fun k ↦ match k with | 0 => Ck0 | 1 => Ck1
  let K : ℝ := Real.exp (1 / 2 : ℝ) + Real.exp (-1 / 2 : ℝ)
  have hC_pos : 0 < witnessC := by dsimp [witnessC]; positivity
  have hCk_curv : ∀ k, HasIntertwiningCurvature (Ck k) K := fun k ↦ by
    rw [show K = witnessC / 2 by dsimp [witnessC, K]; ring]; fin_cases k
    · exact dephasing_component_hasIntertwiningCurvature witnessσ_posDef (hk_gen 0) hC_pos
        (fun X ↦ by rw [alicki_kronLeft_eq_dephasing]; rfl) (fun _ hM ↦ depE0_posSemidef hM)
        depE0_idem_and_mul Ck0
    · exact dephasing_component_hasIntertwiningCurvature witnessσ_posDef (hk_gen 1) hC_pos
        (fun X ↦ by rw [alicki_kronRight_eq_dephasing]; rfl) (fun _ hM ↦ depE1_posSemidef hM)
        depE1_idem_and_mul Ck1
  have hsum_gen := sum_alickiGenerator_isQMSGenerator_of_range_eq witnessσ_posDef v ω hv_inj
    hv_range hv_ne hmod
  have hsum_sym := sum_alickiGenerator_isGNSSymmetric_of_range_eq witnessσ_posDef v ω hv_inj
    hv_range hv_ne hmod
  obtain ⟨C_sum⟩ := exists_firstOrderDiffCalc witnessσ_posDef hsum_gen hsum_sym
  exact ⟨p, α, C_proj, C_single, witnessσ, witnessσ_posDef, d, v, ω, K, Ck, C_sum,
    hp_herm, hp_idem, hp_comm, hα, hp0_ne0, hp0_ne1, hp1_ne0, hp1_ne1, hp01_ne,
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ hα k,
    commutingProjections_hasIntertwiningCurvature p hp_herm hp_idem hp_comm α hα C_proj,
    ⟨hpp.1, hpp.2.2.2.1, hpp.2.2.2.2⟩,
    witnessσ_nonscalar, ⟨0, 0, by norm_num [ω, witnessω0]⟩, hv_inj, hv_range, hv_ne, hmod,
    hcomm, by positivity, hCk_curv, hsum_gen, hsum_sym,
    sum_alickiGenerator_hasIntertwiningCurvature_of_range_eq witnessσ_posDef v ω hv_inj hv_range
      hv_ne hmod hcomm Ck hCk_curv C_sum⟩

end ConcreteWitness

end Papers.arxiv_2401_05179.QuantumMarkovSemigroup
