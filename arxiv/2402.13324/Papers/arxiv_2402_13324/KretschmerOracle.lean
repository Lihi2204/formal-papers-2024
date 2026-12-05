module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.KretschmerOraclePRS
public import Papers.arxiv_2402_13324.KretschmerOracleQMA

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.Monoid

/-!
# Kretschmer's Quantum Oracle Theorem (`thm:kre21`)

Proves almost-sure multi-copy PRS security for Kretschmer's quantum oracle
`kretschmerOracle kretschmerClassicalOracle Ψ` via the BBBV single-key query-weight bound in
`KretschmerOraclePRS.lean` and level-`λ` product-of-spheres concentration, and combines this with
`ae_promiseBQP_eq_promiseQMA_kretschmerOracle` to prove **Theorem `thm:kre21`**
(`main.tex:345-353`).

## Main results

* `ae_existsPRS_kretschmerOracle`: almost surely under `kretschmerMeasure`, `ExistsPRS O id` holds
  for `O = kretschmerOracle kretschmerClassicalOracle Ψ`.
* `exists_kretschmer_oracle`: **Theorem `thm:kre21`** (`main.tex:345-353`), establishing the
  existence of a quantum oracle `O` relative to which `PromiseBQP^O = PromiseQMA^O` (uniformly over
  all input types and encodings) and `λ`-PRSs exist.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal

/-! ### Level-`λ` Haar swap invariance, measurability, and concentration -/

private noncomputable def levelCombine (lam : ℕ) (Ψ_rest : StateSpace)
    (Ψ_lam : (Fin lam → Bool) → Qubits lam) : StateSpace := fun p =>
  if h : p.1 = lam then castQubits h.symm (Ψ_lam (p.2 ∘ Fin.cast h.symm)) else Ψ_rest p

private theorem levelCombine_self (lam : ℕ) (Ψ_rest : StateSpace)
    (Ψ_lam : (Fin lam → Bool) → Qubits lam) (k : Fin lam → Bool) :
    levelCombine lam Ψ_rest Ψ_lam ⟨lam, k⟩ = Ψ_lam k := by
  simp [levelCombine, castQubits_refl]

private theorem levelCombine_update (lam : ℕ) (Ψ_rest : StateSpace)
    (Ψ_lam : (Fin lam → Bool) → Qubits lam) (k : Fin lam → Bool) (ν : Qubits lam) :
    levelCombine lam Ψ_rest (Function.update Ψ_lam k ν) =
      Function.update (levelCombine lam Ψ_rest Ψ_lam) ⟨lam, k⟩ ν := by
  funext ⟨m, k'⟩
  by_cases hm : m = lam
  · subst hm
    simp only [levelCombine, castQubits_refl]
    change Function.update Ψ_lam k ν k' =
      Function.update (fun p : StateIdx => if h : p.1 = m then
        castQubits h.symm (Ψ_lam (p.2 ∘ Fin.cast h.symm)) else Ψ_rest p) ⟨m, k⟩ ν ⟨m, k'⟩
    by_cases hk : k' = k
    · subst hk; simp
    · have hne : (⟨m, k'⟩ : StateIdx) ≠ ⟨m, k⟩ := fun h => hk (eq_of_heq (Sigma.mk.inj h).2)
      simp [Function.update_of_ne hk, Function.update_of_ne hne, castQubits_refl]
  · have hne : (⟨m, k'⟩ : StateIdx) ≠ ⟨lam, k⟩ := fun h => hm (Sigma.mk.inj h).1
    simp [levelCombine, dite_eq_right hm, Function.update_of_ne hne]

private theorem measurable_levelCombine (lam : ℕ) (Ψ_rest : StateSpace) :
    Measurable (levelCombine lam Ψ_rest) := by
  refine measurable_pi_iff.mpr fun p => ?_
  unfold levelCombine
  by_cases h : p.1 = lam
  · simp only [dite_eq_left h]
    exact (castQubits h.symm).continuous.measurable.comp (measurable_pi_apply _)
  · simp only [dite_eq_right h]
    exact measurable_const

private theorem evalBranch_eq_sum_ket (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) (h : Fin t → Bool) :
    A.evalBranch O x ψ t h =
      ∑ z : Fin (A.qWidth x.length) → Bool, ψ.ofLp z • A.evalBranch O x (ket z) t h := by
  have hψ : ψ = ∑ z : Fin (A.qWidth x.length) → Bool, ψ.ofLp z • ket z := by
    ext y; simp [ket_apply]
  have hlin : ∀ (s : Finset (Fin (A.qWidth x.length) → Bool))
      (c : (Fin (A.qWidth x.length) → Bool) → ℂ),
      A.evalBranch O x (∑ z ∈ s, c z • ket z) t h =
        ∑ z ∈ s, c z • A.evalBranch O x (ket z) t h := by
    intro s c
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : A.evalBranch O x (0 : Qubits (A.qWidth x.length)) t h = 0 := by
        simpa using A.evalBranch_smul O x 0 (0 : Qubits (A.qWidth x.length)) t h
      simpa using h0
    | insert z s hz ih =>
      rw [Finset.sum_insert hz, Finset.sum_insert hz, A.evalBranch_add, A.evalBranch_smul, ih]
  conv_lhs => rw [hψ]
  exact hlin Finset.univ (fun z => ψ.ofLp z)

private theorem measurable_acceptProb_joint (A : QPTAlgorithm) (C : List Bool → Bool)
    (x : List Bool) {α : Type*} [MeasurableSpace α]
    {f : α → StateSpace} {g : α → Qubits (A.qWidth x.length)}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => A.acceptProb (kretschmerOracle C (f a)) x (g a) := by
  simp_rw [QPTAlgorithm.acceptProb_eq_sum]
  refine Finset.measurable_sum Finset.univ fun h _ => ?_
  by_cases hb : (A.finish (x, List.ofFn h)).headD false = true
  · simp only [hb, ↓reduceIte]
    have hbr : Measurable fun a => A.evalBranch (kretschmerOracle C (f a)) x (g a)
        (A.steps x.length) h := by
      have heq : (fun a => A.evalBranch (kretschmerOracle C (f a)) x (g a)
            (A.steps x.length) h) =
          fun a => ∑ z : Fin (A.qWidth x.length) → Bool,
            (g a).ofLp z • A.evalBranch (kretschmerOracle C (f a)) x (ket z)
              (A.steps x.length) h :=
        funext fun a => evalBranch_eq_sum_ket A (kretschmerOracle C (f a)) x (g a) _ h
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun z _ => ?_
      have h1 : Measurable fun a => (g a).ofLp z :=
        ((continuous_apply z).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin (A.qWidth x.length) → Bool => ℂ))).measurable.comp hg
      have h2 : Measurable fun a => A.evalBranch (kretschmerOracle C (f a)) x (ket z)
          (A.steps x.length) h :=
        (measurable_evalBranch_kretschmerOracle A C x (ket z) _ h).comp hf
      exact h1.smul h2
    exact (continuous_norm.pow 2).measurable.comp hbr
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact measurable_const

private theorem continuous_stateTensorPow (t n : ℕ) :
    Continuous (stateTensorPow t (n := n)) := by
  have heq : (stateTensorPow t (n := n)) =
      fun φ => WithLp.toLp 2 fun z => ∏ r : Fin t, φ.ofLp (blockSplit t n z r) :=
    funext fun φ => by ext z; exact stateTensorPow_ofLp t φ z
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (t * n) → Bool => ℂ)).comp (continuous_pi fun z => ?_)
  exact continuous_finsetProd Finset.univ fun r _ =>
    (continuous_apply (blockSplit t n z r)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin n → Bool => ℂ))

private noncomputable def swapCoordEquiv (lam : ℕ) (k : Fin lam → Bool) :
    (((Fin lam → Bool) → Qubits lam) × Qubits lam) ≃ᵐ
      (((Fin lam → Bool) → Qubits lam) × Qubits lam) where
  toFun p := (Function.update p.1 k p.2, p.1 k)
  invFun p := (Function.update p.1 k p.2, p.1 k)
  left_inv p := by
    ext j
    · by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp
  right_inv p := by
    ext j
    · by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j => by
      by_cases hj : j = k
      · subst hj; simpa using measurable_snd
      · have hfn : (fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
            Function.update p.1 k p.2 j) = fun p => p.1 j :=
          funext fun p => Function.update_of_ne hj _ _
        rw [hfn]
        exact (measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_fst)
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j => by
      by_cases hj : j = k
      · subst hj; simpa using measurable_snd
      · have hfn : (fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
            Function.update p.1 k p.2 j) = fun p => p.1 j :=
          funext fun p => Function.update_of_ne hj _ _
        rw [hfn]
        exact (measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_fst)

private theorem measurePreserving_swapCoord (lam : ℕ) (k : Fin lam → Bool) :
    let μ_lam := Measure.pi fun _ : Fin lam → Bool => haarStateMeasure lam
    let μ₀ := haarStateMeasure lam
    MeasurePreserving (swapCoordEquiv lam k) (μ_lam.prod μ₀) (μ_lam.prod μ₀) := by
  intro μ_lam μ₀
  let ι := Option (Fin lam → Bool)
  let μ_opt : Measure (ι → Qubits lam) := Measure.pi fun _ : ι => μ₀
  let toProd : (ι → Qubits lam) ≃ᵐ ((Fin lam → Bool) → Qubits lam) × Qubits lam :=
    { toFun := fun g => (fun j => g (some j), g none)
      invFun := fun p i => match i with | some j => p.1 j | none => p.2
      left_inv := fun g => by funext i; cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      measurable_toFun :=
        (measurable_pi_iff.mpr fun j => measurable_pi_apply (some j)).prodMk
          (measurable_pi_apply none)
      measurable_invFun := measurable_pi_iff.mpr fun i => by
        cases i with
        | none => exact measurable_snd
        | some j => exact (measurable_pi_apply j).comp measurable_fst }
  have hmp_toProd : MeasurePreserving toProd μ_opt (μ_lam.prod μ₀) := by
    let p : ι → Prop := fun i => i.isSome = true
    have hsplit := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : ι => μ₀) p
    let eSome : {i : ι // p i} ≃ (Fin lam → Bool) :=
      { toFun := fun ⟨i, hi⟩ => i.get hi
        invFun := fun j => ⟨some j, rfl⟩
        left_inv := fun ⟨i, hi⟩ => by cases i with | none => simp [p] at hi | some _ => rfl
        right_inv := fun _ => rfl }
    let eNone : {i : ι // ¬ p i} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨none, by simp [p]⟩
        left_inv := fun ⟨i, hi⟩ => by cases i with | none => rfl | some _ => simp [p] at hi
        right_inv := fun _ => rfl }
    let f1 : ({i : ι // p i} → Qubits lam) → ((Fin lam → Bool) → Qubits lam) :=
      fun u j => u (eSome.symm j)
    let f2 : ({i : ι // ¬ p i} → Qubits lam) → Qubits lam :=
      fun u => u (eNone.symm ())
    have hf1_meas : Measurable f1 :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply (eSome.symm j)
    have hf2_meas : Measurable f2 := measurable_pi_apply (eNone.symm ())
    have hmp1 : MeasurePreserving f1 (Measure.pi fun _ : {i : ι // p i} => μ₀) μ_lam := by
      refine ⟨hf1_meas, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hf1_meas (MeasurableSet.univ_pi hs)]
      have hpre : f1 ⁻¹' Set.univ.pi s = Set.univ.pi fun i : {i : ι // p i} => s (eSome i) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, f1]
        constructor
        · intro h i; simpa [Equiv.symm_apply_apply] using h (eSome i)
        · intro h j; simpa [Equiv.apply_symm_apply] using h (eSome.symm j)
      rw [hpre, Measure.pi_pi]
      exact Fintype.prod_equiv eSome (fun i => μ₀ (s (eSome i))) (fun j => μ₀ (s j)) fun _ => rfl
    have hmp2 : MeasurePreserving f2 (Measure.pi fun _ : {i : ι // ¬ p i} => μ₀) μ₀ := by
      refine ⟨hf2_meas, ?_⟩
      ext s hs
      rw [Measure.map_apply hf2_meas hs]
      have hpre : f2 ⁻¹' s = Set.univ.pi fun _ : {i : ι // ¬ p i} => s := by
        ext u
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, f2]
        constructor
        · intro h i
          have hi : i = eNone.symm () := eNone.injective (Subsingleton.elim _ _)
          rwa [hi]
        · intro h; exact h _
      rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_congr eNone,
        Fintype.card_unique, pow_one]
    have hcomp : (toProd : (ι → Qubits lam) → _) =
        Prod.map f1 f2 ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Qubits lam) p) := by
      funext g
      ext <;> rfl
    rw [hcomp]
    exact (hmp1.prod hmp2).comp hsplit
  let σ : ι ≃ ι := Equiv.swap none (some k)
  let perm : (ι → Qubits lam) → (ι → Qubits lam) := fun g i => g (σ i)
  have hperm_meas : Measurable perm := measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have hmp_perm : MeasurePreserving perm μ_opt μ_opt := by
    refine ⟨hperm_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hperm_meas (MeasurableSet.univ_pi hs)]
    have hpre : perm ⁻¹' Set.univ.pi s = Set.univ.pi fun i : ι => s (σ.symm i) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, perm]
      constructor
      · intro h i; simpa [Equiv.apply_symm_apply] using h (σ.symm i)
      · intro h i; simpa [Equiv.symm_apply_apply] using h (σ i)
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv σ.symm (fun i => μ₀ (s (σ.symm i))) (fun i => μ₀ (s i)) fun _ => rfl
  have hswap_eq : (swapCoordEquiv lam k : _ → _) = toProd ∘ perm ∘ toProd.symm := by
    funext ⟨f, ν⟩
    ext j
    · dsimp only [Function.comp_apply, swapCoordEquiv, toProd, perm, σ, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, MeasurableEquiv.symm_mk, Equiv.coe_fn_symm_mk]
      by_cases hj : j = k
      · subst hj; simp [Equiv.swap_apply_right]
      · have hne1 : some j ≠ (none : ι) := Option.some_ne_none j
        have hne2 : some j ≠ some k := fun h => hj (Option.some.inj h)
        simp [Function.update_of_ne hj, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · dsimp only [Function.comp_apply, swapCoordEquiv, toProd, perm, σ, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, MeasurableEquiv.symm_mk, Equiv.coe_fn_symm_mk]
      simp [Equiv.swap_apply_left]
  rw [hswap_eq]
  exact hmp_toProd.comp (hmp_perm.comp hmp_toProd.symm)

private theorem level_expectation_gap_le (C : List Bool → Bool) (t : Polynomial ℕ)
    (A : QPTAlgorithm) (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * lam)
    (lam : ℕ) (Ψ_rest : StateSpace) :
    let μ_lam := Measure.pi fun _ : Fin lam → Bool => haarStateMeasure lam
    let G : ((Fin lam → Bool) → Qubits lam) → ℝ := fun Ψ_lam =>
      let Ψ := levelCombine lam Ψ_rest Ψ_lam
      prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam -
        prsIdealProb (kretschmerOracle C Ψ) id t A hq lam
    |∫ Ψ_lam, G Ψ_lam ∂μ_lam| ≤
      4 * (A.steps (encUnary lam).length : ℝ) / Real.sqrt ((2 : ℝ) ^ lam) := by
  intro μ_lam G
  let μ₀ := haarStateMeasure lam
  let x := encUnary lam
  let accOf : ((Fin lam → Bool) → Qubits lam) → Qubits lam → ℝ := fun Ψ_lam ν =>
    A.acceptProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam)) x
      (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν))
  have hacc_meas : Measurable (Function.uncurry accOf) := by
    refine measurable_acceptProb_joint A C x
      ((measurable_levelCombine lam Ψ_rest).comp measurable_fst) ?_
    exact ((castQubits (hq lam).symm).continuous.comp
      (continuous_stateTensorPow (t.eval lam) lam)).measurable.comp measurable_snd
  have hμ₀_unit : ∀ᵐ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam ∂(μ_lam.prod μ₀),
      ‖p.2‖ = 1 :=
    (MeasureTheory.measurePreserving_snd (μ := μ_lam) (ν := μ₀)).quasiMeasurePreserving.ae
      (ae_norm_eq_one_haarStateMeasure lam)
  have hacc_int : Integrable (Function.uncurry accOf) (μ_lam.prod μ₀) := by
    refine Integrable.of_bound hacc_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hμ₀_unit] with p hp
    dsimp only [Function.uncurry, accOf]
    rw [Real.norm_eq_abs, abs_of_nonneg (A.acceptProb_nonneg _ _ _)]
    exact A.acceptProb_le_one _ _ (by
      rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hp, one_pow])
  have hreal_k_int : ∀ k : Fin lam → Bool,
      Integrable (fun Ψ_lam => accOf Ψ_lam (Ψ_lam k)) μ_lam := fun k => by
    have hm : Measurable fun Ψ_lam => accOf Ψ_lam (Ψ_lam k) :=
      hacc_meas.comp (measurable_id.prodMk (measurable_pi_apply k))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    have hk_unit : ∀ᵐ Ψ_lam ∂μ_lam, ‖Ψ_lam k‖ = 1 :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin lam → Bool => μ₀) k).quasiMeasurePreserving.ae
        (ae_norm_eq_one_haarStateMeasure lam)
    filter_upwards [hk_unit] with Ψ_lam hΨk
    dsimp only [accOf]
    rw [Real.norm_eq_abs, abs_of_nonneg (A.acceptProb_nonneg _ _ _)]
    exact A.acceptProb_le_one _ _ (by
      rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hΨk, one_pow])
  have hreal_k_prod_int : ∀ k : Fin lam → Bool,
      Integrable (fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam => accOf p.1 (p.1 k))
        (μ_lam.prod μ₀) := fun k => by
    have hm : Measurable fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
        accOf p.1 (p.1 k) :=
      hacc_meas.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_fst))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    have hk_unit : ∀ᵐ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam ∂(μ_lam.prod μ₀),
        ‖p.1 k‖ = 1 :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin lam → Bool => μ₀) k).comp
        (MeasureTheory.measurePreserving_fst (μ := μ_lam) (ν := μ₀))).quasiMeasurePreserving.ae
        (ae_norm_eq_one_haarStateMeasure lam)
    filter_upwards [hk_unit] with p hp
    dsimp only [accOf]
    rw [Real.norm_eq_abs, abs_of_nonneg (A.acceptProb_nonneg _ _ _)]
    exact A.acceptProb_le_one _ _ (by
      rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hp, one_pow])
  have hreal_k : ∀ k : Fin lam → Bool,
      (∫ Ψ_lam, accOf Ψ_lam (Ψ_lam k) ∂μ_lam) =
        ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam,
          accOf (Function.update p.1 k p.2) p.2 ∂(μ_lam.prod μ₀) := fun k => by
    have hprod_eq : (∫ Ψ_lam, accOf Ψ_lam (Ψ_lam k) ∂μ_lam) =
        ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam,
          accOf p.1 (p.1 k) ∂(μ_lam.prod μ₀) := by
      rw [MeasureTheory.integral_prod _ (hreal_k_prod_int k)]
      simp
    rw [hprod_eq]
    have hsw := measurePreserving_swapCoord lam k
    have hcomp := (hsw.integral_comp'
      (g := fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam => accOf p.1 (p.1 k))).symm
    simpa [swapCoordEquiv] using hcomp
  have hideal_eq : (∫ Ψ_lam, prsIdealProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam))
        id t A hq lam ∂μ_lam) =
      ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam, accOf p.1 p.2 ∂(μ_lam.prod μ₀) := by
    simp_rw [prsIdealProb_eq]
    exact (MeasureTheory.integral_prod (Function.uncurry accOf) hacc_int).symm
  have hF_real_int : Integrable (fun Ψ_lam =>
        prsRealProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam)) id
          (fun m k => levelCombine lam Ψ_rest Ψ_lam ⟨m, k⟩) t A hq lam) μ_lam := by
    have heq : (fun Ψ_lam => prsRealProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam)) id
          (fun m k => levelCombine lam Ψ_rest Ψ_lam ⟨m, k⟩) t A hq lam) =
        fun Ψ_lam => ((2 : ℝ) ^ lam)⁻¹ * ∑ k : Fin lam → Bool, accOf Ψ_lam (Ψ_lam k) := by
      funext Ψ_lam
      rw [prsRealProb_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [accOf, levelCombine_self, x]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun k _ => hreal_k_int k).const_mul _
  have hF_ideal_int : Integrable (fun Ψ_lam =>
        prsIdealProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam)) id t A hq lam) μ_lam := by
    simp_rw [prsIdealProb_eq]
    exact hacc_int.integral_prod_left
  have hupd_int : ∀ k : Fin lam → Bool,
      Integrable (fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
        accOf (Function.update p.1 k p.2) p.2) (μ_lam.prod μ₀) := fun k => by
    have hm : Measurable fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
        accOf (Function.update p.1 k p.2) p.2 :=
      hacc_meas.comp ((measurable_fst.comp (swapCoordEquiv lam k).measurable).prodMk measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hμ₀_unit] with p hp
    dsimp only [accOf]
    rw [Real.norm_eq_abs, abs_of_nonneg (A.acceptProb_nonneg _ _ _)]
    exact A.acceptProb_le_one _ _ (by
      rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hp, one_pow])
  have hdiff_int : Integrable (fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
        ((2 : ℝ) ^ lam)⁻¹ *
          ∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2))
      (μ_lam.prod μ₀) :=
    (integrable_finsetSum Finset.univ fun k _ => (hupd_int k).sub hacc_int).const_mul _
  have hint_G : ∫ Ψ_lam, G Ψ_lam ∂μ_lam =
      ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam,
        ((2 : ℝ) ^ lam)⁻¹ *
          ∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2)
        ∂(μ_lam.prod μ₀) := by
    dsimp only [G]
    rw [integral_sub hF_real_int hF_ideal_int, hideal_eq]
    have hreal_eq : (∫ Ψ_lam, prsRealProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam)) id
          (fun m k => levelCombine lam Ψ_rest Ψ_lam ⟨m, k⟩) t A hq lam ∂μ_lam) =
        ((2 : ℝ) ^ lam)⁻¹ * ∑ k : Fin lam → Bool,
          ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam,
            accOf (Function.update p.1 k p.2) p.2 ∂(μ_lam.prod μ₀) := by
      have heq : (fun Ψ_lam => prsRealProb (kretschmerOracle C (levelCombine lam Ψ_rest Ψ_lam)) id
            (fun m k => levelCombine lam Ψ_rest Ψ_lam ⟨m, k⟩) t A hq lam) =
          fun Ψ_lam => ((2 : ℝ) ^ lam)⁻¹ * ∑ k : Fin lam → Bool, accOf Ψ_lam (Ψ_lam k) := by
        funext Ψ_lam; rw [prsRealProb_eq]; congr 1
        refine Finset.sum_congr rfl fun k _ => by simp only [accOf, levelCombine_self, x]
      rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun k _ => hreal_k_int k]
      congr 1
      exact Finset.sum_congr rfl fun k _ => hreal_k k
    have hsub_int : ∀ k : Fin lam → Bool,
        Integrable (fun p : ((Fin lam → Bool) → Qubits lam) × Qubits lam =>
          accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2) (μ_lam.prod μ₀) := fun k =>
      (hupd_int k).sub hacc_int
    rw [hreal_eq, integral_const_mul, integral_finsetSum Finset.univ fun k _ => hsub_int k]
    have hsub_sum : (∑ k : Fin lam → Bool,
          ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam,
            (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2) ∂(μ_lam.prod μ₀)) =
        (∑ k : Fin lam → Bool,
          ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam,
            accOf (Function.update p.1 k p.2) p.2 ∂(μ_lam.prod μ₀)) -
        (2 : ℝ) ^ lam *
          ∫ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam, accOf p.1 p.2 ∂(μ_lam.prod μ₀) := by
      have h1 : ∀ k : Fin lam → Bool,
          (∫ p, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2) ∂(μ_lam.prod μ₀)) =
            (∫ p, accOf (Function.update p.1 k p.2) p.2 ∂(μ_lam.prod μ₀)) -
            (∫ p, accOf p.1 p.2 ∂(μ_lam.prod μ₀)) := fun k => integral_sub (hupd_int k) hacc_int
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    rw [hsub_sum, mul_sub]
    have h2ne : (2 : ℝ) ^ lam ≠ 0 := by positivity
    field_simp [h2ne]
  have hpt : ∀ᵐ p : ((Fin lam → Bool) → Qubits lam) × Qubits lam ∂(μ_lam.prod μ₀),
      |((2 : ℝ) ^ lam)⁻¹ *
          ∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2)| ≤
        4 * (A.steps x.length : ℝ) / Real.sqrt ((2 : ℝ) ^ lam) := by
    filter_upwards [hμ₀_unit] with p hp
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ lam)⁻¹)]
    have hsum_abs :
        |∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2)| ≤
          ∑ k : Fin lam → Bool, |accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2| :=
      Finset.abs_sum_le_sum_abs _ _
    have hbb := sum_abs_acceptProb_update_sub_le A C (levelCombine lam Ψ_rest p.1) lam x
      (ψ := castQubits (hq lam).symm (stateTensorPow (t.eval lam) p.2))
      (by rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hp, one_pow]) p.2
    have hbb' : ∑ k : Fin lam → Bool, |accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2| ≤
        4 * (A.steps x.length : ℝ) * Real.sqrt ((2 : ℝ) ^ lam) := by
      simpa only [accOf, levelCombine_update] using hbb
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
    have hrt : ((2 : ℝ) ^ lam)⁻¹ * (4 * (A.steps x.length : ℝ) * Real.sqrt ((2 : ℝ) ^ lam)) =
        4 * (A.steps x.length : ℝ) / Real.sqrt ((2 : ℝ) ^ lam) := by
      have hsq : Real.sqrt ((2 : ℝ) ^ lam) * Real.sqrt ((2 : ℝ) ^ lam) = (2 : ℝ) ^ lam :=
        Real.mul_self_sqrt h2pos.le
      have hrt_ne : Real.sqrt ((2 : ℝ) ^ lam) ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
      field_simp [h2pos.ne', hrt_ne]
      nlinarith [hsq]
    calc ((2 : ℝ) ^ lam)⁻¹ *
            |∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2)|
        ≤ ((2 : ℝ) ^ lam)⁻¹ *
            ∑ k : Fin lam → Bool, |accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2| :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ ≤ ((2 : ℝ) ^ lam)⁻¹ * (4 * (A.steps x.length : ℝ) * Real.sqrt ((2 : ℝ) ^ lam)) :=
          mul_le_mul_of_nonneg_left hbb' (by positivity)
      _ = 4 * (A.steps x.length : ℝ) / Real.sqrt ((2 : ℝ) ^ lam) := hrt
  rw [hint_G]
  calc |∫ p, ((2 : ℝ) ^ lam)⁻¹ *
          ∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2)
          ∂(μ_lam.prod μ₀)|
      ≤ ∫ p, |((2 : ℝ) ^ lam)⁻¹ *
          ∑ k : Fin lam → Bool, (accOf (Function.update p.1 k p.2) p.2 - accOf p.1 p.2)|
          ∂(μ_lam.prod μ₀) := abs_integral_le_integral_abs
    _ ≤ ∫ _p, (4 * (A.steps x.length : ℝ) / Real.sqrt ((2 : ℝ) ^ lam)) ∂(μ_lam.prod μ₀) :=
        integral_mono_ae hdiff_int.abs (integrable_const _) hpt
    _ = 4 * (A.steps x.length : ℝ) / Real.sqrt ((2 : ℝ) ^ lam) := by simp

private def levelSubEquiv (W lam : ℕ) :
    {q : (activeIdxFinset W ∪ levelIdxFinset lam : Finset StateIdx) // q.1.1 = lam} ≃
      (Fin lam → Bool) where
  toFun q := q.1.1.2 ∘ Fin.cast q.2.symm
  invFun k := ⟨⟨⟨lam, k⟩, Finset.mem_union_right _ (mem_levelIdxFinset.mpr rfl)⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨m, k⟩, hm⟩, hEq⟩
    dsimp only at hEq
    subst hEq
    rfl
  right_inv _ := rfl

private theorem kretschmer_prs_tail_prob_le (C : List Bool → Bool) (t : Polynomial ℕ)
    (A : QPTAlgorithm) (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * lam)
    {lam : ℕ} (h16 : 16 ≤ lam)
    (hgap : 4 * (A.steps (encUnary lam).length : ℝ) ≤ (2 : ℝ) ^ (lam / 4))
    (hconc_exp : 128 * (12 * (A.steps (encUnary lam).length : ℝ) +
        2 * ((t.eval lam : ℕ) : ℝ) + 1) ^ 2 *
        ((lam + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (lam / 4)) :
    kretschmerMeasure {Ψ : StateSpace |
        2 * ((2 : ℝ) ^ (lam / 4))⁻¹ ≤
          |prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam -
            prsIdealProb (kretschmerOracle C Ψ) id t A hq lam|} ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ lam) := by
  let x := encUnary lam
  let W := A.width x.length
  let T := A.steps x.length
  let r : ℝ := ((2 : ℝ) ^ (lam / 4))⁻¹
  let L : ℝ := 12 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ) + 1
  have hr_pos : 0 < r := by positivity
  have hL_pos : 0 < L := by positivity
  let U : Finset StateIdx := activeIdxFinset W ∪ levelIdxFinset lam
  let pLev : U → Prop := fun q => q.1.1 = lam
  let eLev : {q : U // pLev q} ≃ (Fin lam → Bool) := levelSubEquiv W lam
  let rebuild :
      ((q : {q : U // pLev q}) → Qubits q.1.1.1) × ((q : {q : U // ¬ pLev q}) → Qubits q.1.1.1) →
      StateSpace := fun pr p =>
    if hU : p ∈ U then
      if hL : p.1 = lam then pr.1 ⟨⟨p, hU⟩, hL⟩ else pr.2 ⟨⟨p, hU⟩, hL⟩
    else zeroKet p.1
  have hrebuild_meas : Measurable rebuild := by
    refine measurable_pi_iff.mpr fun p => ?_
    unfold rebuild
    by_cases hU : p ∈ U
    · by_cases hL : p.1 = lam
      · simp only [dite_eq_left hU, dite_eq_left hL]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [dite_eq_left hU, dite_eq_right hL]
        exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dite_eq_right hU]
      exact measurable_const
  let μU : Measure ((q : U) → Qubits q.1.1) := Measure.pi fun q : U => haarStateMeasure q.1.1
  let μLevSub : Measure ((q : {q : U // pLev q}) → Qubits q.1.1.1) :=
    Measure.pi fun q : {q : U // pLev q} => haarStateMeasure q.1.1.1
  let μRestSub : Measure ((q : {q : U // ¬ pLev q}) → Qubits q.1.1.1) :=
    Measure.pi fun q : {q : U // ¬ pLev q} => haarStateMeasure q.1.1.1
  let μ_lam : Measure ((Fin lam → Bool) → Qubits lam) :=
    Measure.pi fun _ : Fin lam → Bool => haarStateMeasure lam
  have hmp_res : MeasurePreserving U.restrict kretschmerMeasure μU := by
    rw [kretschmerMeasure_eq]
    exact ⟨Finset.measurable_restrict U,
      Measure.infinitePi_map_restrict
        (μ := fun q : StateIdx => haarStateMeasure q.1) (I := U)⟩
  have hmp_split : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun q : U => Qubits q.1.1) pLev)
      μU (μLevSub.prod μRestSub) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun q : U => haarStateMeasure q.1.1) pLev
  let toPair : StateSpace →
      ((q : {q : U // pLev q}) → Qubits q.1.1.1) × ((q : {q : U // ¬ pLev q}) → Qubits q.1.1.1) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun q : U => Qubits q.1.1) pLev) ∘ U.restrict
  have hmp_pair : MeasurePreserving toPair kretschmerMeasure (μLevSub.prod μRestSub) :=
    hmp_split.comp hmp_res
  let advFn : StateSpace → ℝ := fun Ψ =>
    prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam -
      prsIdealProb (kretschmerOracle C Ψ) id t A hq lam
  have hadv_meas : Measurable advFn := by
    have hreal_m : Measurable fun Ψ : StateSpace =>
        prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam := by
      simp_rw [prsRealProb_eq]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ => ?_)
      exact measurable_acceptProb_joint A C x measurable_id
        (((castQubits (hq lam).symm).continuous.comp
          (continuous_stateTensorPow (t.eval lam) lam)).measurable.comp
          (measurable_pi_apply (⟨lam, k⟩ : StateIdx)))
    have hideal_m : Measurable fun Ψ : StateSpace =>
        prsIdealProb (kretschmerOracle C Ψ) id t A hq lam := by
      let g : StateSpace → Qubits lam → ℝ := fun Ψ ν =>
        A.acceptProb (kretschmerOracle C Ψ) x
          (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν))
      have hg_m : Measurable (Function.uncurry g) :=
        measurable_acceptProb_joint A C x measurable_fst
          (((castQubits (hq lam).symm).continuous.comp
            (continuous_stateTensorPow (t.eval lam) lam)).measurable.comp measurable_snd)
      have hfun : (fun Ψ : StateSpace => prsIdealProb (kretschmerOracle C Ψ) id t A hq lam) =
          fun Ψ => ∫ ν, g Ψ ν ∂(haarStateMeasure lam) :=
        funext fun Ψ => prsIdealProb_eq _ id t A hq lam
      rw [hfun]
      exact hg_m.stronglyMeasurable.integral_prod_right.measurable
    exact hreal_m.sub hideal_m
  have hadv_congr : ∀ Ψ : StateSpace, advFn Ψ = advFn (rebuild (toPair Ψ)) := fun Ψ => by
    have hact : ∀ p ∈ activeIdxFinset W, Ψ p = rebuild (toPair Ψ) p := fun p hp => by
      have hpU : p ∈ U := Finset.mem_union_left _ hp
      dsimp only [rebuild, toPair, Function.comp_apply]
      by_cases hL : p.1 = lam
      · simp only [dite_eq_left hpU, dite_eq_left hL]; rfl
      · simp only [dite_eq_left hpU, dite_eq_right hL]; rfl
    have hlev : ∀ k : Fin lam → Bool, Ψ ⟨lam, k⟩ = rebuild (toPair Ψ) ⟨lam, k⟩ := fun k => by
      have hpU : (⟨lam, k⟩ : StateIdx) ∈ U :=
        Finset.mem_union_right _ (mem_levelIdxFinset.mpr rfl)
      dsimp only [rebuild, toPair, Function.comp_apply]
      simp only [dite_eq_left hpU]; rfl
    have hreal : prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam =
        prsRealProb (kretschmerOracle C (rebuild (toPair Ψ))) id
          (fun m k => rebuild (toPair Ψ) ⟨m, k⟩) t A hq lam := by
      rw [prsRealProb_eq, prsRealProb_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlev k]
      exact A.acceptProb_congr_oracle x (fun m hm => kretschmerOracle_congr_state C hm hact) _
    have hideal : prsIdealProb (kretschmerOracle C Ψ) id t A hq lam =
        prsIdealProb (kretschmerOracle C (rebuild (toPair Ψ))) id t A hq lam := by
      rw [prsIdealProb_eq, prsIdealProb_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
      exact A.acceptProb_congr_oracle x (fun m hm => kretschmerOracle_congr_state C hm hact) _
    simp only [advFn, hreal, hideal]
  let S : Set (((q : {q : U // pLev q}) → Qubits q.1.1.1) ×
      ((q : {q : U // ¬ pLev q}) → Qubits q.1.1.1)) :=
    {pr | 2 * r ≤ |advFn (rebuild pr)|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hadv_meas.comp hrebuild_meas))
  have hpre_eq : {Ψ : StateSpace | 2 * r ≤ |advFn Ψ|} = toPair ⁻¹' S := by
    ext Ψ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    rw [hadv_congr Ψ]
  rw [show {Ψ : StateSpace | 2 * ((2 : ℝ) ^ (lam / 4))⁻¹ ≤
        |prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam -
          prsIdealProb (kretschmerOracle C Ψ) id t A hq lam|} =
      toPair ⁻¹' S from hpre_eq,
    ← Measure.map_apply hmp_pair.measurable hS_meas, hmp_pair.map_eq,
    Measure.prod_apply_symm hS_meas]
  have hrest_unit : ∀ᵐ Ψ_rest ∂μRestSub, ∀ q : {q : U // ¬ pLev q}, ‖Ψ_rest q‖ = 1 := by
    rw [ae_all_iff]
    intro q
    have hmp := MeasureTheory.measurePreserving_eval
      (fun u : {q : U // ¬ pLev q} => haarStateMeasure u.1.1.1) q
    exact hmp.quasiMeasurePreserving.ae (ae_norm_eq_one_haarStateMeasure q.1.1.1)
  have hslice_le : ∀ᵐ Ψ_rest ∂μRestSub,
      μLevSub {Ψ_l | (Ψ_l, Ψ_rest) ∈ S} ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ lam) := by
    filter_upwards [hrest_unit] with Ψ_rest hrest
    let Φ_rest : StateSpace := fun p =>
      if hU : p ∈ U then
        if hL : p.1 = lam then zeroKet p.1 else Ψ_rest ⟨⟨p, hU⟩, hL⟩
      else zeroKet p.1
    let F : ((Fin lam → Bool) → Qubits lam) → ℝ := fun Ψ_lam =>
      advFn (levelCombine lam Φ_rest Ψ_lam)
    have hF_meas : Measurable F := hadv_meas.comp (measurable_levelCombine lam Φ_rest)
    have hF_bd : ∀ Ψ_lam, (∀ k, ‖Ψ_lam k‖ = 1) → |F Ψ_lam| ≤ 1 := fun Ψ_lam h1 => by
      have hreal0 : 0 ≤ prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam)) id
          (fun m k => levelCombine lam Φ_rest Ψ_lam ⟨m, k⟩) t A hq lam := by
        rw [prsRealProb_eq]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => A.acceptProb_nonneg _ _ _)
      have hreal1 : prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam)) id
          (fun m k => levelCombine lam Φ_rest Ψ_lam ⟨m, k⟩) t A hq lam ≤ 1 := by
        rw [prsRealProb_eq]
        have hsum : ∑ k : Fin lam → Bool,
              A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam)) x
                (castQubits (hq lam).symm
                  (stateTensorPow (t.eval lam) (levelCombine lam Φ_rest Ψ_lam ⟨lam, k⟩))) ≤
            (2 : ℝ) ^ lam := by
          calc _ ≤ ∑ _k : Fin lam → Bool, (1 : ℝ) :=
                Finset.sum_le_sum fun k _ => A.acceptProb_le_one _ _ (by
                  rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, levelCombine_self, h1 k,
                    one_pow])
            _ = (2 : ℝ) ^ lam := by simp [Fintype.card_bool]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
        rw [inv_mul_le_iff₀ h2pos, mul_one]; exact hsum
      have hideal0 : 0 ≤ prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam))
          id t A hq lam := by
        rw [prsIdealProb_eq]
        exact integral_nonneg fun _ => A.acceptProb_nonneg _ _ _
      have hideal1 : prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam))
          id t A hq lam ≤ 1 := by
        rw [prsIdealProb_eq]
        have hm : Measurable fun ν : Qubits lam =>
            A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)) :=
          measurable_acceptProb_joint A C x measurable_const
            (((castQubits (hq lam).symm).continuous.comp
              (continuous_stateTensorPow (t.eval lam) lam)).measurable)
        have hint : Integrable (fun ν : Qubits lam =>
            A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)))
            (haarStateMeasure lam) := by
          refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
          filter_upwards [ae_norm_eq_one_haarStateMeasure lam] with ν hν
          rw [Real.norm_eq_abs, abs_of_nonneg (A.acceptProb_nonneg _ _ _)]
          exact A.acceptProb_le_one _ _ (by
            rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hν, one_pow])
        calc ∫ ν, A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ_lam)) x
                (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν))
                ∂(haarStateMeasure lam)
            ≤ ∫ _ν, (1 : ℝ) ∂(haarStateMeasure lam) := by
              refine integral_mono_ae hint (integrable_const 1) ?_
              filter_upwards [ae_norm_eq_one_haarStateMeasure lam] with ν hν
              exact A.acceptProb_le_one _ _ (by
                rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hν, one_pow])
          _ = 1 := by simp
      rw [abs_le]
      dsimp only [F, advFn]
      constructor <;> linarith
    have hF_lip : ∀ Ψ₁ Ψ₂, (∀ k, ‖Ψ₁ k‖ = 1) → (∀ k, ‖Ψ₂ k‖ = 1) →
        |F Ψ₁ - F Ψ₂| ≤ L * prodSphereDist Ψ₁ Ψ₂ := fun Ψ₁ Ψ₂ h1 h2 => by
      set Δ := prodSphereDist Ψ₁ Ψ₂
      have hΔ : 0 ≤ Δ := prodSphereDist_nonneg Ψ₁ Ψ₂
      have hunit : ∀ (Φ : (Fin lam → Bool) → Qubits lam), (∀ k, ‖Φ k‖ = 1) →
          ∀ p ∈ activeIdxFinset W, ‖levelCombine lam Φ_rest Φ p‖ = 1 := fun Φ hΦ p hp => by
        unfold levelCombine
        by_cases hL : p.1 = lam
        · simp only [dite_eq_left hL, LinearIsometryEquiv.norm_map]; exact hΦ _
        · have hpU : p ∈ U := Finset.mem_union_left _ hp
          simp only [dite_eq_right hL, Φ_rest, dite_eq_left hpU]
          exact hrest ⟨⟨p, hpU⟩, hL⟩
      have hdist_act : ∀ p ∈ activeIdxFinset W,
          ‖levelCombine lam Φ_rest Ψ₁ p - levelCombine lam Φ_rest Ψ₂ p‖ ≤ Δ := fun p _ => by
        unfold levelCombine
        by_cases hL : p.1 = lam
        · simp only [dite_eq_left hL, ← map_sub, LinearIsometryEquiv.norm_map]
          exact norm_sub_le_prodSphereDist Ψ₁ Ψ₂ _
        · simp only [dite_eq_right hL, sub_self, norm_zero]; exact hΔ
      have hor_lip : ∀ (ψ : Qubits (A.qWidth x.length)), ‖ψ‖ = 1 →
          |A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x ψ -
            A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x ψ| ≤
          6 * (T : ℝ) * Δ := fun ψ hψ =>
        abs_acceptProb_kretschmerOracle_sub_le A C x hψ (hunit Ψ₁ h1) (hunit Ψ₂ h2) hΔ hdist_act
      have hreal_diff :
          |prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) id
              (fun m k => levelCombine lam Φ_rest Ψ₁ ⟨m, k⟩) t A hq lam -
            prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) id
              (fun m k => levelCombine lam Φ_rest Ψ₂ ⟨m, k⟩) t A hq lam| ≤
          (6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ := by
        rw [prsRealProb_eq, prsRealProb_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ lam)⁻¹), ← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin lam → Bool,
            |A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x
                (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₁ k))) -
              A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
                (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₂ k)))| ≤
            (6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ := fun k => by
          have hψ1 : ‖castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₁ k))‖ = 1 := by
            rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, h1 k, one_pow]
          have hψ2 : ‖castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₂ k))‖ = 1 := by
            rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, h2 k, one_pow]
          have hstep1 := hor_lip _ hψ1
          have hstep2 := A.abs_acceptProb_input_sub_le
            (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x hψ1 hψ2
          have hten : ‖castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₁ k)) -
                castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₂ k))‖ ≤
              ((t.eval lam : ℕ) : ℝ) * Δ := by
            rw [← map_sub, LinearIsometryEquiv.norm_map]
            exact (norm_stateTensorPow_sub_le (t.eval lam) (h1 k) (h2 k)).trans
              (mul_le_mul_of_nonneg_left (norm_sub_le_prodSphereDist Ψ₁ Ψ₂ k) (Nat.cast_nonneg _))
          have htri := abs_sub_le
            (A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₁ k))))
            (A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₁ k))))
            (A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₂ k))))
          linarith
        have hsum_le : |∑ k : Fin lam → Bool,
              (A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x
                  (castQubits (hq lam).symm
                    (stateTensorPow (t.eval lam) (levelCombine lam Φ_rest Ψ₁ ⟨lam, k⟩))) -
                A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
                  (castQubits (hq lam).symm
                    (stateTensorPow (t.eval lam) (levelCombine lam Φ_rest Ψ₂ ⟨lam, k⟩))))| ≤
            (2 : ℝ) ^ lam * ((6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ) := by
          calc _ ≤ ∑ k : Fin lam → Bool,
                |A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x
                    (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₁ k))) -
                  A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
                    (castQubits (hq lam).symm (stateTensorPow (t.eval lam) (Ψ₂ k)))| := by
                simp_rw [levelCombine_self]
                exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin lam → Bool, (6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ :=
                Finset.sum_le_sum fun k _ => hterm k
            _ = (2 : ℝ) ^ lam * ((6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ) := by
                simp [Fintype.card_bool]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
        calc ((2 : ℝ) ^ lam)⁻¹ * _
            ≤ ((2 : ℝ) ^ lam)⁻¹ *
                ((2 : ℝ) ^ lam * ((6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (6 * (T : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ)) * Δ := by
              rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
      have hideal_diff :
          |prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) id t A hq lam -
            prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) id t A hq lam| ≤
          6 * (T : ℝ) * Δ := by
        rw [prsIdealProb_eq, prsIdealProb_eq]
        have hint : ∀ (Φ : (Fin lam → Bool) → Qubits lam),
            Integrable (fun ν : Qubits lam =>
              A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Φ)) x
                (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)))
              (haarStateMeasure lam) := fun Φ => by
          have hm := measurable_acceptProb_joint A C x (f := fun _ => levelCombine lam Φ_rest Φ)
            measurable_const
            (((castQubits (hq lam).symm).continuous.comp
              (continuous_stateTensorPow (t.eval lam) lam)).measurable)
          refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
          filter_upwards [ae_norm_eq_one_haarStateMeasure lam] with ν hν
          rw [Real.norm_eq_abs, abs_of_nonneg (A.acceptProb_nonneg _ _ _)]
          exact A.acceptProb_le_one _ _ (by
            rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hν, one_pow])
        change |∫ ν : Qubits lam, A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)) ∂(haarStateMeasure lam) -
            ∫ ν : Qubits lam, A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
              (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)) ∂(haarStateMeasure lam)| ≤
          6 * (T : ℝ) * Δ
        rw [← integral_sub (hint Ψ₁) (hint Ψ₂)]
        calc |∫ ν, _ ∂(haarStateMeasure lam)|
            ≤ ∫ ν, |A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) x
                  (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν)) -
                A.acceptProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) x
                  (castQubits (hq lam).symm (stateTensorPow (t.eval lam) ν))|
                ∂(haarStateMeasure lam) := abs_integral_le_integral_abs
          _ ≤ ∫ _ν, (6 * (T : ℝ) * Δ) ∂(haarStateMeasure lam) := by
              refine integral_mono_ae ((hint Ψ₁).sub (hint Ψ₂)).abs (integrable_const _) ?_
              filter_upwards [ae_norm_eq_one_haarStateMeasure lam] with ν hν
              exact hor_lip _ (by
                rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hν, one_pow])
          _ = 6 * (T : ℝ) * Δ := by simp
      dsimp only [F, advFn, L]
      have htri : |(prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) id
            (fun m k => levelCombine lam Φ_rest Ψ₁ ⟨m, k⟩) t A hq lam -
          prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) id t A hq lam) -
          (prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) id
            (fun m k => levelCombine lam Φ_rest Ψ₂ ⟨m, k⟩) t A hq lam -
          prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) id t A hq lam)| ≤
          |prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) id
            (fun m k => levelCombine lam Φ_rest Ψ₁ ⟨m, k⟩) t A hq lam -
          prsRealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) id
            (fun m k => levelCombine lam Φ_rest Ψ₂ ⟨m, k⟩) t A hq lam| +
          |prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₁)) id t A hq lam -
          prsIdealProb (kretschmerOracle C (levelCombine lam Φ_rest Ψ₂)) id t A hq lam| := by
        have heq : ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) := fun _ _ _ _ => by ring
        rw [heq]
        exact abs_sub _ _
      nlinarith
    -- Check `htail_small` and concentration bound on `Fin lam → Bool`.
    have hnorm_sum : (∑ _k : Fin lam → Bool, Real.exp (-(2 ^ lam : ℝ) / 8)) ≤
        (4 * (2 : ℝ) ^ lam)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      set dR : ℝ := (2 : ℝ) ^ lam
      have hd_ge : (65536 : ℝ) ≤ dR := by
        have hnat : 65536 ≤ 2 ^ lam :=
          (show 65536 = 2 ^ 16 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) h16
        change (65536 : ℝ) ≤ (2 : ℝ) ^ lam
        exact_mod_cast hnat
      have hexp3 : 4 * dR ^ 2 ≤ Real.exp (dR / 8) := by
        have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ dR / 24)
          (by linarith [Real.add_one_le_exp (dR / 24)] : dR / 24 ≤ Real.exp (dR / 24)) 3
        have h2 : (Real.exp (dR / 24)) ^ 3 = Real.exp (dR / 8) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h2] at h1
        have h3 : 4 * dR ^ 2 ≤ (dR / 24) ^ 3 := by nlinarith
        exact h3.trans h1
      have hpos : 0 < Real.exp (dR / 8) := Real.exp_pos _
      rw [show -dR / 8 = -(dR / 8) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * dR)]
      linarith
    have htail_small :
        2 * (1 : ℝ) * (∑ _k : Fin lam → Bool, Real.exp (-(2 ^ lam : ℝ) / 8)) ≤ r / 2 := by
      have hpow_le : (2 : ℝ) ^ (lam / 4) ≤ (2 : ℝ) ^ lam :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_le_self lam 4)
      have h1 : 2 * (4 * (2 : ℝ) ^ lam)⁻¹ ≤ r / 2 := by
        dsimp only [r]
        have hden : (0 : ℝ) < (2 : ℝ) ^ (lam / 4) := by positivity
        have hden2 : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
        rw [show 2 * (4 * (2 : ℝ) ^ lam)⁻¹ = (2 * (2 : ℝ) ^ lam)⁻¹ by ring,
          show ((2 : ℝ) ^ (lam / 4))⁻¹ / 2 = (2 * (2 : ℝ) ^ (lam / 4))⁻¹ by ring]
        exact inv_anti₀ (by positivity) (by linarith)
      linarith
    have hconc := product_sphere_lipschitz_concentration
      (A := Fin lam → Bool) (dim := fun _ => lam) (d_min := 2 ^ lam) (Nat.one_le_two_pow)
      (fun _ => le_rfl) hF_meas (B := 1) (L := L) (r := r)
      zero_le_one hL_pos hr_pos hF_bd hF_lip htail_small
    -- Compare `|𝔼[F]| ≤ r`.
    have hmean_le : |∫ Φ, F Φ ∂μ_lam| ≤ r := by
      have hgap_lam := level_expectation_gap_le C t A hq lam Φ_rest
      have h4le : 4 * (lam / 4) ≤ lam := Nat.mul_div_le lam 4
      have hpow4 : ((2 : ℝ) ^ (lam / 4)) ^ 4 ≤ (2 : ℝ) ^ lam := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hsqrt_ge : ((2 : ℝ) ^ (lam / 4)) ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ lam) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : (((2 : ℝ) ^ (lam / 4)) ^ 2) ^ 2 = ((2 : ℝ) ^ (lam / 4)) ^ 4 := by ring
        linarith
      have hdiv_le : 4 * (T : ℝ) / Real.sqrt ((2 : ℝ) ^ lam) ≤ r := by
        dsimp only [r]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h1 : ((2 : ℝ) ^ (lam / 4))⁻¹ * ((2 : ℝ) ^ (lam / 4)) ^ 2 = (2 : ℝ) ^ (lam / 4) := by
          have hne : (2 : ℝ) ^ (lam / 4) ≠ 0 := by positivity
          field_simp [hne]
        calc 4 * (T : ℝ) ≤ (2 : ℝ) ^ (lam / 4) := hgap
          _ = ((2 : ℝ) ^ (lam / 4))⁻¹ * ((2 : ℝ) ^ (lam / 4)) ^ 2 := h1.symm
          _ ≤ ((2 : ℝ) ^ (lam / 4))⁻¹ * Real.sqrt ((2 : ℝ) ^ lam) :=
              mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      exact hgap_lam.trans hdiv_le
    -- Upper bound the concentration RHS by `2 * (1/2)^lam`.
    have hrhs_le :
        (∑ _k : Fin lam → Bool, Real.exp (-(2 ^ lam : ℝ) / 8)) +
          2 * Real.exp (-((2 ^ lam : ℕ) : ℝ) * r ^ 2 / (128 * L ^ 2)) ≤
        2 * (1 / 2 : ℝ) ^ lam := by
      have hterm1 : (∑ _k : Fin lam → Bool, Real.exp (-(2 ^ lam : ℝ) / 8)) ≤ (1 / 2 : ℝ) ^ lam := by
        have h1 : (4 * (2 : ℝ) ^ lam)⁻¹ ≤ (1 / 2 : ℝ) ^ lam := by
          rw [one_div, inv_pow]
          exact inv_anti₀ (by positivity) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ lam by positivity])
        exact hnorm_sum.trans h1
      have hterm2 : 2 * Real.exp (-((2 ^ lam : ℕ) : ℝ) * r ^ 2 / (128 * L ^ 2)) ≤
          (1 / 2 : ℝ) ^ lam := by
        have hpow4 : ((2 : ℝ) ^ (lam / 4)) ^ 4 ≤ ((2 ^ lam : ℕ) : ℝ) := by
          push_cast; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hdr2 : (2 : ℝ) ^ (lam / 4) ≤ ((2 ^ lam : ℕ) : ℝ) * r ^ 2 := by
          dsimp only [r]
          have hne : (2 : ℝ) ^ (lam / 4) ≠ 0 := by positivity
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (lam / 4) :=
            one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hsq_ge : (2 : ℝ) ^ (lam / 4) ≤ ((2 : ℝ) ^ (lam / 4)) ^ 2 := by nlinarith
          have hmul : ((2 : ℝ) ^ (lam / 4)) ^ 2 =
              ((2 : ℝ) ^ (lam / 4)) ^ 4 * (((2 : ℝ) ^ (lam / 4))⁻¹) ^ 2 := by
            field_simp [hne]
          calc (2 : ℝ) ^ (lam / 4) ≤ ((2 : ℝ) ^ (lam / 4)) ^ 2 := hsq_ge
            _ = ((2 : ℝ) ^ (lam / 4)) ^ 4 * (((2 : ℝ) ^ (lam / 4))⁻¹) ^ 2 := hmul
            _ ≤ ((2 ^ lam : ℕ) : ℝ) * (((2 : ℝ) ^ (lam / 4))⁻¹) ^ 2 :=
                mul_le_mul_of_nonneg_right hpow4 (by positivity)
        have hexp_le : Real.exp (-((2 ^ lam : ℕ) : ℝ) * r ^ 2 / (128 * L ^ 2)) ≤
            Real.exp (-((lam + 2 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 128 * L ^ 2)]
          have h1 : 128 * L ^ 2 * ((lam + 2 : ℕ) : ℝ) ≤ ((2 ^ lam : ℕ) : ℝ) * r ^ 2 :=
            hconc_exp.trans hdr2
          linarith
        have h2exp : (2 : ℝ) ^ (lam + 2) ≤ Real.exp ((lam + 2 : ℕ) : ℝ) := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hp := pow_le_pow_left₀ (by norm_num) h2 (lam + 2)
          rwa [← Real.exp_nat_mul, mul_one] at hp
        have h2_le : 2 * Real.exp (-((lam + 2 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ lam := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have hmul : (1 / 2 : ℝ) ^ lam * (2 : ℝ) ^ (lam + 2) = 4 := by
            rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
          calc (2 : ℝ) ≤ 4 := by norm_num
            _ = (1 / 2 : ℝ) ^ lam * (2 : ℝ) ^ (lam + 2) := hmul.symm
            _ ≤ (1 / 2 : ℝ) ^ lam * Real.exp ((lam + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left h2exp (by positivity)
        linarith
      linarith
    -- Map `μLevSub` onto `μ_lam` via `eLev`.
    let mkLev : (Fin lam → Bool) → {q : U // pLev q} := fun k =>
      ⟨⟨⟨lam, k⟩, Finset.mem_union_right _ (mem_levelIdxFinset.mpr rfl)⟩, rfl⟩
    let castLev : ((q : {q : U // pLev q}) → Qubits q.1.1.1) →
        ((Fin lam → Bool) → Qubits lam) :=
      fun Ψ_l k => Ψ_l (mkLev k)
    have hcast_meas : Measurable castLev :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply (mkLev k)
    have hmp_cast : MeasurePreserving castLev μLevSub μ_lam := by
      refine ⟨hcast_meas, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hcast_meas (MeasurableSet.univ_pi hs)]
      have hpre : castLev ⁻¹' Set.univ.pi s =
          Set.univ.pi fun q : {q : U // pLev q} => castQubits q.2.symm '' s (eLev q) := by
        ext Ψ_l
        rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_univ_pi]
        constructor
        · intro h q
          refine ⟨castQubits q.2 (Ψ_l q), ?_, ?_⟩
          · have hq : q = mkLev (eLev q) := (eLev.symm_apply_apply q).symm
            have hstep : ∀ {a b : {q : U // pLev q}} (hab : a = b),
                castQubits a.2 (Ψ_l a) = castQubits b.2 (Ψ_l b) := by
              rintro a _ rfl; rfl
            rw [hstep hq, castQubits_refl]
            exact h (eLev q)
          · have hinv : ∀ {m₁ m₂ : ℕ} (h12 : m₁ = m₂) (v : Qubits m₁),
                castQubits h12.symm (castQubits h12 v) = v := by
              rintro _ _ rfl v; rw [castQubits_refl, castQubits_refl]
            exact hinv q.2 (Ψ_l q)
        · intro h k
          obtain ⟨v, hv, hveq⟩ := h (mkLev k)
          have hek : eLev (mkLev k) = k := eLev.apply_symm_apply k
          rw [hek] at hv
          rw [castQubits_refl] at hveq
          dsimp only [castLev]
          rwa [← hveq]
      rw [hpre, Measure.pi_pi]
      have hterm_eq : ∀ q : {q : U // pLev q},
          haarStateMeasure q.1.1.1 (castQubits q.2.symm '' s (eLev q)) =
            haarStateMeasure lam (s (eLev q)) := fun q => by
        have hgen : ∀ {m₁ : ℕ} (hm : m₁ = lam) (A : Set (Qubits lam)),
            haarStateMeasure m₁ (castQubits hm.symm '' A) = haarStateMeasure lam A := by
          rintro _ rfl A
          simp [castQubits_refl]
        exact hgen q.2 (s (eLev q))
      simp_rw [hterm_eq]
      exact Fintype.prod_equiv eLev
        (fun q => haarStateMeasure lam (s (eLev q)))
        (fun k => haarStateMeasure lam (s k))
        (fun _ => rfl)
    have hsub_slice : {Ψ_l | (Ψ_l, Ψ_rest) ∈ S} ⊆
        castLev ⁻¹' {Ψ_lam | r ≤ |F Ψ_lam - ∫ Φ, F Φ ∂μ_lam|} := by
      intro Ψ_l hΨ_l
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S] at hΨ_l ⊢
      have heq_adv : advFn (rebuild (Ψ_l, Ψ_rest)) = F (castLev Ψ_l) := by
        have hpt_eq : ∀ p : StateIdx, rebuild (Ψ_l, Ψ_rest) p =
            levelCombine lam Φ_rest (castLev Ψ_l) p := fun ⟨m, k⟩ => by
          unfold rebuild levelCombine Φ_rest castLev
          by_cases hL : m = lam
          · subst hL
            have hpU : (⟨m, k⟩ : StateIdx) ∈ U :=
              Finset.mem_union_right _ (mem_levelIdxFinset.mpr rfl)
            simp only [dite_eq_left hpU, ↓reduceDIte, castQubits_refl, mkLev]
            rfl
          · simp only [dite_eq_right hL]
        have heq_fn : rebuild (Ψ_l, Ψ_rest) = levelCombine lam Φ_rest (castLev Ψ_l) :=
          funext hpt_eq
        rw [heq_fn]
      rw [heq_adv] at hΨ_l
      have htri : |F (castLev Ψ_l)| ≤ |F (castLev Ψ_l) - ∫ Φ, F Φ ∂μ_lam| + |∫ Φ, F Φ ∂μ_lam| := by
        have := abs_add_le (F (castLev Ψ_l) - ∫ Φ, F Φ ∂μ_lam) (∫ Φ, F Φ ∂μ_lam)
        simpa using this
      linarith
    have hevt_meas : MeasurableSet {Ψ_lam | r ≤ |F Ψ_lam - ∫ Φ, F Φ ∂μ_lam|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hF_meas.sub measurable_const))
    calc μLevSub {Ψ_l | (Ψ_l, Ψ_rest) ∈ S}
        ≤ μLevSub (castLev ⁻¹' {Ψ_lam | r ≤ |F Ψ_lam - ∫ Φ, F Φ ∂μ_lam|}) :=
          measure_mono hsub_slice
      _ = μ_lam {Ψ_lam | r ≤ |F Ψ_lam - ∫ Φ, F Φ ∂μ_lam|} := by
          rw [← Measure.map_apply hcast_meas hevt_meas, hmp_cast.map_eq]
      _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ lam) := by
          have hne : μ_lam {Ψ_lam | r ≤ |F Ψ_lam - ∫ Φ, F Φ ∂μ_lam|} ≠ ⊤ := measure_ne_top _ _
          rw [← ENNReal.ofReal_toReal hne]
          exact ENNReal.ofReal_le_ofReal (hconc.trans hrhs_le)
  calc ∫⁻ Ψ_rest, μLevSub {Ψ_l | (Ψ_l, Ψ_rest) ∈ S} ∂μRestSub
      ≤ ∫⁻ _Ψ_rest, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ lam) ∂μRestSub :=
        lintegral_mono_ae hslice_le
    _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ lam) := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ### Almost-sure `λ`-PRS existence and Theorem `thm:kre21` -/

private theorem ae_all_of_countable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] {p : α → ι → Prop} :
    (∀ᵐ a ∂μ, ∀ i, p a i) ↔ ∀ i, ∀ᵐ a ∂μ, p a i :=
  ae_all_iff

private theorem ae_prs_secure_pair (C : List Bool → Bool) (t : Polynomial ℕ)
    (A : QPTAlgorithm) (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * lam) :
    ∀ᵐ Ψ ∂kretschmerMeasure,
      Negligible (prsAdvantage (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq) := by
  obtain ⟨pS, hpS, hbdS⟩ := A.computableInPolyTime_steps.polyBounded_length
  rw [Cslib.polynomiallyBounded_iff_le] at hpS
  rcases hpS with ⟨cS, dS, hcdS⟩
  obtain ⟨cT, dT, hcdT⟩ := poly_nat_eval_le t
  have hsteps_le : ∀ lam : ℕ, A.steps (encUnary lam).length ≤ cS * (lam + 1) ^ dS := fun lam => by
    have h1 := hbdS lam
    have hu : ∀ k : ℕ, (encUnary k).length = k := fun _ => List.length_replicate
    dsimp only at h1
    rw [hu, hu] at h1
    rw [hu]
    exact h1.trans (hcdS lam)
  have ht_le : ∀ lam : ℕ, t.eval lam ≤ cT * (lam + 1) ^ dT := hcdT
  have hgap_ev : ∀ᶠ lam : ℕ in Filter.atTop,
      4 * (A.steps (encUnary lam).length : ℝ) ≤ (2 : ℝ) ^ (lam / 4) := by
    filter_upwards [poly_le_two_pow_div_four (4 * cS) dS] with lam hlam
    have hs : (A.steps (encUnary lam).length : ℝ) ≤ (cS : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dS := by
      exact_mod_cast hsteps_le lam
    have : 4 * (A.steps (encUnary lam).length : ℝ) ≤
        ((4 * cS : ℕ) : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dS := by
      push_cast at hs ⊢
      linarith
    exact this.trans hlam
  have hconc_ev : ∀ᶠ lam : ℕ in Filter.atTop,
      128 * (12 * (A.steps (encUnary lam).length : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ) + 1) ^ 2 *
        ((lam + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (lam / 4) := by
    let C₁ := 12 * cS + 2 * cT + 1
    let d₁ := max dS dT
    filter_upwards [poly_le_two_pow_div_four (256 * C₁ * C₁) (2 * d₁ + 1)] with lam hlam
    have h1 : (1 : ℝ) ≤ ((lam + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos lam
    have hs : (A.steps (encUnary lam).length : ℝ) ≤ (cS : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d₁ := by
      have : (A.steps (encUnary lam).length : ℝ) ≤ (cS : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dS := by
        exact_mod_cast hsteps_le lam
      exact this.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (le_max_left _ _)) (Nat.cast_nonneg _))
    have ht : ((t.eval lam : ℕ) : ℝ) ≤ (cT : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d₁ := by
      have : ((t.eval lam : ℕ) : ℝ) ≤ (cT : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dT := by
        exact_mod_cast ht_le lam
      exact this.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (le_max_right _ _)) (Nat.cast_nonneg _))
    have hL_le : 12 * (A.steps (encUnary lam).length : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ) + 1 ≤
        (C₁ : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d₁ := by
      have hpow1 : (1 : ℝ) ≤ ((lam + 1 : ℕ) : ℝ) ^ d₁ := one_le_pow₀ h1
      have : (C₁ : ℝ) = 12 * (cS : ℝ) + 2 * (cT : ℝ) + 1 := by simp [C₁]
      nlinarith
    have hlam2 : ((lam + 2 : ℕ) : ℝ) ≤ 2 * ((lam + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hLsq : (12 * (A.steps (encUnary lam).length : ℝ) + 2 * ((t.eval lam : ℕ) : ℝ) + 1) ^ 2 ≤
        ((C₁ : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d₁) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL_le 2
    have hcomb : 128 * (12 * (A.steps (encUnary lam).length : ℝ) +
          2 * ((t.eval lam : ℕ) : ℝ) + 1) ^ 2 *
        ((lam + 2 : ℕ) : ℝ) ≤
        ((256 * C₁ * C₁ : ℕ) : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ (2 * d₁ + 1) := by
      have heq : ((256 * C₁ * C₁ : ℕ) : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ (2 * d₁ + 1) =
          128 * (((C₁ : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d₁) ^ 2) * (2 * ((lam + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [pow_succ, mul_pow, ← pow_mul, mul_comm d₁ 2]
        ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hLsq (by norm_num : (0 : ℝ) ≤ 128)
      exact mul_le_mul h1 hlam2 (by positivity) (by positivity)
    exact hcomb.trans hlam
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 16).and (hgap_ev.and hconc_ev))
  let E : ℕ → Set StateSpace := fun lam =>
    if N₀ ≤ lam then
      {Ψ : StateSpace | 2 * ((2 : ℝ) ^ (lam / 4))⁻¹ ≤
        |prsRealProb (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq lam -
          prsIdealProb (kretschmerOracle C Ψ) id t A hq lam|}
    else ∅
  have hE_le : ∀ lam : ℕ, kretschmerMeasure (E lam) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ lam) :=
    fun lam => by
      dsimp only [E]
      by_cases hge : N₀ ≤ lam
      · simp only [hge, ↓reduceIte]
        obtain ⟨h16, hgap, hconc⟩ := hN₀ lam hge
        exact kretschmer_prs_tail_prob_le C t A hq h16 hgap hconc
      · simp [hge]
  have htsum_ne : (∑' lam : ℕ, kretschmerMeasure (E lam)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun lam => by positivity)
      (summable_geometric_two.mul_left 2)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with Ψ hΨ
  refine negligible_of_eventually_le negligible_two_mul_inv_two_pow_div_four ?_
  filter_upwards [hΨ, Filter.eventually_ge_atTop N₀] with lam hnot hge
  simp only [E, hge, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnot
  rw [prsAdvantage_eq]
  exact Real.toNNReal_le_toNNReal hnot.le

/-- Almost surely under `kretschmerMeasure`, the Kretschmer oracle
`O = kretschmerOracle kretschmerClassicalOracle Ψ` admits a `λ`-qubit PRS (`ExistsPRS O id`). -/
theorem ae_existsPRS_kretschmerOracle :
    ∀ᵐ Ψ ∂kretschmerMeasure,
      ExistsPRS (kretschmerOracle kretschmerClassicalOracle Ψ) id := by
  let C := kretschmerClassicalOracle
  have hall_sec : ∀ᵐ Ψ ∂kretschmerMeasure,
      ∀ (t : Polynomial ℕ) (A : QPTAlgorithm)
        (hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * lam),
        Negligible (prsAdvantage (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) t A hq) := by
    have hpair : ∀ᵐ Ψ ∂kretschmerMeasure, ∀ p : Polynomial ℕ × QPTAlgorithm,
        ∀ hq : ∀ lam, p.2.qWidth (encUnary lam).length = p.1.eval lam * lam,
          Negligible (prsAdvantage (kretschmerOracle C Ψ) id (fun m k => Ψ ⟨m, k⟩) p.1 p.2 hq) := by
      have hprod_count : Countable (Polynomial ℕ × QPTAlgorithm) :=
        @instCountableProd _ _ countable_polynomial_nat inferInstance
      rw [@ae_all_of_countable _ _ _ _ hprod_count]
      rintro ⟨t, A⟩
      by_cases hex : ∃ hq : ∀ lam, A.qWidth (encUnary lam).length = t.eval lam * lam, True
      · obtain ⟨hq₀, _⟩ := hex
        filter_upwards [ae_prs_secure_pair C t A hq₀] with Ψ hsec hq
        exact hsec
      · refine Filter.Eventually.of_forall fun _ hq => (hex ⟨hq, trivial⟩).elim
    filter_upwards [hpair] with Ψ hΨ t A hq
    exact hΨ (t, A) hq
  filter_upwards [ae_norm_eq_one_kretschmerMeasure, hall_sec] with Ψ hΨ hsec
  rw [existsPRS_iff]
  refine ⟨fun lam k => Ψ ⟨lam, k⟩, ?_⟩
  exact
    { efficient := ⟨kretschmerPRSGen, kretschmerPRSGen_outQubits, prepares_kretschmerPRSGen C Ψ hΨ⟩
      pseudorandom := fun t A hq => hsec t A hq }

/-- **Theorem `thm:kre21` (`main.tex:345-353`, Kretschmer 2021)**: there exists a quantum oracle `O`
relative to which `PromiseBQP^O = PromiseQMA^O` (uniformly over all input types and encodings)
and `λ`-qubit pseudorandom quantum states exist. -/
theorem exists_kretschmer_oracle :
    ∃ O : QuantumOracle,
      (∀ {α : Type} (enc : α ↪ List Bool), PromiseBQPOracle O enc = PromiseQMAOracle O enc) ∧
      ExistsPRS O id := by
  have hboth : ∀ᵐ Ψ ∂kretschmerMeasure,
      (∀ {α : Type} (enc : α ↪ List Bool),
        PromiseBQPOracle (kretschmerOracle kretschmerClassicalOracle Ψ) enc =
          PromiseQMAOracle (kretschmerOracle kretschmerClassicalOracle Ψ) enc) ∧
      ExistsPRS (kretschmerOracle kretschmerClassicalOracle Ψ) id :=
    ae_promiseBQP_eq_promiseQMA_kretschmerOracle.and ae_existsPRS_kretschmerOracle
  obtain ⟨Ψ, hΨ⟩ := hboth.exists
  exact ⟨kretschmerOracle kretschmerClassicalOracle Ψ, hΨ.1, hΨ.2⟩

end Papers.arxiv_2402_13324
