module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17084.AdaptiveConditions

/-!
# Homogeneous Pair-Chain Trajectories and Successive Hit Times

This module constructs the homogeneous Markov pair-chain trajectory law `homogTraj κ z`,
establishes strong-Markov prefix/shift disintegration identities, diagonal absorption, and the
measurability and shift calculus for truncated first hitting times `truncHit`, successive visit
times `visitTime`, and inter-visit gap times `gapTime` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.homogTraj`, `Papers.arxiv_2411_17084.map_eval_homogTraj`,
  `Papers.arxiv_2411_17084.isCoupling_pow_slice`: homogeneous pair-chain trajectory laws and
  `t`-step marginal couplings.
* `Papers.arxiv_2411_17084.nextHit`, `Papers.arxiv_2411_17084.truncHit`,
  `Papers.arxiv_2411_17084.visitTime`, `Papers.arxiv_2411_17084.gapTime`: hitting, truncated
  hitting, successive visit, and inter-visit gap times.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 4 proof of Theorem 8
  (lines 729–768): shift operator $\theta_n$, first hit time $\tau_S$, successive hit times
  $\sigma_k$, and total hit times $\tau_n$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2411_17084

section PairChainMarkov

/-- One-step pair kernel lifted to finite trajectory prefixes. -/
def homogStep {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, X × X) (X × X) :=
  κ.comap (fun h ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- `homogStep` is a Markov kernel whenever `κ` is. -/
instance instIsMarkovKernelHomogStep {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (homogStep κ n) := by
  rw [homogStep]; infer_instance

/-- Homogeneous trajectory law of `κ` initialized at `z : X × X`. -/
def homogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) : Measure (ℕ → X × X) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ X × X) (Measure.dirac z) (homogStep κ)

/-- `homogTraj` is a probability measure. -/
instance instIsProbabilityMeasureHomogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) :
    IsProbabilityMeasure (homogTraj κ z) := by
  rw [homogTraj]; infer_instance

/-- One-step disintegration of `homogTraj` along `(frestrictLe b ω, ω (b + 1))`. -/
lemma lintegral_frestrictLe_succ_homogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) (b : ℕ)
    {F : (Π _ : Finset.Iic b, X × X) × (X × X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (frestrictLe b ω, ω (b + 1)) ∂homogTraj κ z =
      ∫⁻ ω, (∫⁻ w, F (frestrictLe b ω, w) ∂κ (ω b)) ∂homogTraj κ z := by
  rw [homogTraj, lintegral_frestrictLe_succ_trajMeasure _ _ b hF]
  refine lintegral_congr fun ω ↦ ?_
  simp [homogStep, Kernel.comap_apply, frestrictLe_apply]

/-- Time-`t` marginal of `homogTraj κ z` equals `(κ ^ t) z`. -/
lemma map_eval_homogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) (t : ℕ) :
    (homogTraj κ z).map (fun ω ↦ ω t) = (κ ^ t) z := by
  induction t with
  | zero =>
    rw [homogTraj, map_eval_zero_trajMeasure, pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ t ih =>
    ext A hA
    rw [Measure.map_apply (measurable_pi_apply (t + 1)) hA, ← lintegral_indicator_one
      ((measurable_pi_apply (t + 1)) hA)]
    let F : (Π _ : Finset.Iic t, X × X) × (X × X) → ℝ≥0∞ := fun p ↦ A.indicator 1 p.2
    have hF : Measurable F := (measurable_const.indicator hA).comp measurable_snd
    have heq : (∫⁻ ω, ((fun ω : ℕ → X × X ↦ ω (t + 1)) ⁻¹' A).indicator 1 ω ∂homogTraj κ z) =
        ∫⁻ ω, F (frestrictLe t ω, ω (t + 1)) ∂homogTraj κ z := rfl
    rw [heq, lintegral_frestrictLe_succ_homogTraj κ z t hF]
    have hinner : ∀ p : X × X, ∫⁻ w, F (frestrictLe t (fun _ ↦ p), w) ∂κ p = κ p A := fun p ↦
      lintegral_indicator_one hA
    have hcongr : (∫⁻ ω, ∫⁻ w, F (frestrictLe t ω, w) ∂κ (ω t) ∂homogTraj κ z) =
        ∫⁻ ω, κ (ω t) A ∂homogTraj κ z :=
      lintegral_congr fun ω ↦ lintegral_indicator_one hA
    rw [hcongr, ← lintegral_map (κ.measurable_coe hA) (measurable_pi_apply t), ih]
    have hpow : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by
      simpa only [Nat.add_comm t 1, pow_one] using Kernel.pow_add κ 1 t
    rw [hpow, Kernel.comp_apply' _ _ _ hA]

/-- Iterating a one-step coupling kernel produces a `t`-step coupling of `kernelAt P γ ^ t`. -/
lemma isCoupling_pow_slice {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) (κ : Kernel (X × X) (X × X))
    (γ : Y) (hκ : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)))
    (t : ℕ) (z : X × X) :
    TauCeti.IsCoupling ((κ ^ t) z) ((kernelAt P γ ^ t) z.1) ((kernelAt P γ ^ t) z.2) := by
  induction t with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply]
    exact ⟨Measure.map_dirac' measurable_fst z, Measure.map_dirac' measurable_snd z⟩
  | succ t ih =>
    have hk : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by
      simpa only [Nat.add_comm t 1, pow_one] using Kernel.pow_add κ 1 t
    have hp : kernelAt P γ ^ (t + 1) = kernelAt P γ ∘ₖ (kernelAt P γ ^ t) := by
      simpa only [Nat.add_comm t 1, pow_one] using Kernel.pow_add (kernelAt P γ) 1 t
    rw [hk, hp]
    refine ⟨?_, ?_⟩ <;> ext A hA
    · calc ((κ ∘ₖ (κ ^ t)) z).fst A
          = ((κ ∘ₖ (κ ^ t)) z) (Prod.fst ⁻¹' A) := Measure.fst_apply hA
        _ = ∫⁻ p, κ p (Prod.fst ⁻¹' A) ∂((κ ^ t) z) := Kernel.comp_apply' _ _ _ (measurable_fst hA)
        _ = ∫⁻ p, (κ p).fst A ∂((κ ^ t) z) := lintegral_congr fun p ↦ (Measure.fst_apply hA).symm
        _ = ∫⁻ p, P (γ, p.1) A ∂((κ ^ t) z) := lintegral_congr fun p ↦ by rw [(hκ p).1]
        _ = ∫⁻ x, P (γ, x) A ∂(((κ ^ t) z).map Prod.fst) :=
            (lintegral_map ((kernelAt P γ).measurable_coe hA) measurable_fst).symm
        _ = ∫⁻ x, kernelAt P γ x A ∂((kernelAt P γ ^ t) z.1) := by rw [← Measure.fst, ih.1]; rfl
        _ = ((kernelAt P γ ∘ₖ (kernelAt P γ ^ t)) z.1) A := (Kernel.comp_apply' _ _ _ hA).symm
    · calc ((κ ∘ₖ (κ ^ t)) z).snd A
          = ((κ ∘ₖ (κ ^ t)) z) (Prod.snd ⁻¹' A) := Measure.snd_apply hA
        _ = ∫⁻ p, κ p (Prod.snd ⁻¹' A) ∂((κ ^ t) z) := Kernel.comp_apply' _ _ _ (measurable_snd hA)
        _ = ∫⁻ p, (κ p).snd A ∂((κ ^ t) z) := lintegral_congr fun p ↦ (Measure.snd_apply hA).symm
        _ = ∫⁻ p, P (γ, p.2) A ∂((κ ^ t) z) := lintegral_congr fun p ↦ by rw [(hκ p).2]
        _ = ∫⁻ y, P (γ, y) A ∂(((κ ^ t) z).map Prod.snd) :=
            (lintegral_map ((kernelAt P γ).measurable_coe hA) measurable_snd).symm
        _ = ∫⁻ y, kernelAt P γ y A ∂((kernelAt P γ ^ t) z.2) := by rw [← Measure.snd, ih.2]; rfl
        _ = ((kernelAt P γ ∘ₖ (kernelAt P γ ^ t)) z.2) A := (Kernel.comp_apply' _ _ _ hA).symm

/-- Once a pair chain hits the diagonal, it stays on the diagonal a.s. -/
lemma homogTraj_diag_absorb {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ]
    (hdiag : ∀ x : X, κ (x, x) {p : X × X | p.1 ≠ p.2} = 0) (z : X × X) (t : ℕ) :
    homogTraj κ z {ω | ∃ k ≤ t, (ω k).1 = (ω k).2 ∧ (ω t).1 ≠ (ω t).2} = 0 := by
  have hne : ∀ j : ℕ, MeasurableSet {ω : ℕ → X × X | (ω j).1 ≠ (ω j).2} := fun j ↦
    ((measurable_pi_apply j).fst.prodMk (measurable_pi_apply j).snd) measurableSet_diagonal.compl
  have heq : ∀ j : ℕ, MeasurableSet {ω : ℕ → X × X | (ω j).1 = (ω j).2} := fun j ↦
    ((measurable_pi_apply j).fst.prodMk (measurable_pi_apply j).snd) measurableSet_diagonal
  have hpair : ∀ k a : ℕ,
      homogTraj κ z {ω | (ω a).1 = (ω a).2 ∧ (ω (a + k)).1 ≠ (ω (a + k)).2} = 0 := by
    intro k; induction k with
    | zero =>
      intro a
      rw [show {ω : ℕ → X × X | (ω a).1 = (ω a).2 ∧ (ω (a + 0)).1 ≠ (ω (a + 0)).2} = ∅ by
        ext ω; simp, measure_empty]
    | succ k ih =>
      intro a
      have hsub : {ω : ℕ → X × X | (ω a).1 = (ω a).2 ∧ (ω (a + (k + 1))).1 ≠ (ω (a + (k + 1))).2} ⊆
          {ω | (ω a).1 = (ω a).2 ∧ (ω (a + k)).1 ≠ (ω (a + k)).2} ∪
            {ω | (ω (a + k)).1 = (ω (a + k)).2 ∧ (ω (a + k + 1)).1 ≠ (ω (a + k + 1)).2} := by
        intro ω ⟨ha, hne1⟩
        by_cases hmid : (ω (a + k)).1 = (ω (a + k)).2
        · exact Or.inr ⟨hmid, by simpa [add_assoc] using hne1⟩
        · exact Or.inl ⟨ha, hmid⟩
      have hstep0 :
          homogTraj κ z {ω | (ω (a + k)).1 = (ω (a + k)).2 ∧
            (ω (a + k + 1)).1 ≠ (ω (a + k + 1)).2} = 0 := by
        have hm : MeasurableSet {ω : ℕ → X × X |
            (ω (a + k)).1 = (ω (a + k)).2 ∧ (ω (a + k + 1)).1 ≠ (ω (a + k + 1)).2} :=
          (heq (a + k)).inter (hne (a + k + 1))
        let F : (Π _ : Finset.Iic (a + k), X × X) × (X × X) → ℝ≥0∞ :=
          {p | (p.1 ⟨a + k, Finset.mem_Iic.2 le_rfl⟩).1 =
              (p.1 ⟨a + k, Finset.mem_Iic.2 le_rfl⟩).2 ∧ p.2.1 ≠ p.2.2}.indicator 1
        have hF : Measurable F := measurable_const.indicator
          (((by fun_prop : Measurable fun p : (Π _ : Finset.Iic (a + k), X × X) × (X × X) ↦
            ((p.1 ⟨a + k, Finset.mem_Iic.2 le_rfl⟩).1,
              (p.1 ⟨a + k, Finset.mem_Iic.2 le_rfl⟩).2)) measurableSet_diagonal).inter
            ((by fun_prop : Measurable fun p : (Π _ : Finset.Iic (a + k), X × X) × (X × X) ↦
              (p.2.1, p.2.2)) measurableSet_diagonal.compl))
        have hInd : (∫⁻ ω, {ω : ℕ → X × X | (ω (a + k)).1 = (ω (a + k)).2 ∧
              (ω (a + k + 1)).1 ≠ (ω (a + k + 1)).2}.indicator
              (1 : (ℕ → X × X) → ℝ≥0∞) ω ∂homogTraj κ z) =
            ∫⁻ ω, F (frestrictLe (a + k) ω, ω (a + k + 1)) ∂homogTraj κ z := rfl
        rw [← lintegral_indicator_one hm, hInd, lintegral_frestrictLe_succ_homogTraj κ z (a + k) hF]
        have hzero : ∀ ω : ℕ → X × X,
            ∫⁻ w, F (frestrictLe (a + k) ω, w) ∂κ (ω (a + k)) = 0 := fun ω ↦ by
          by_cases hω : (ω (a + k)).1 = (ω (a + k)).2
          · have heqF : (fun w : X × X ↦ F (frestrictLe (a + k) ω, w)) =
                ((diagonal X)ᶜ).indicator 1 := by
              ext w
              by_cases hw : w.1 = w.2 <;> simp [F, frestrictLe_apply, hω, hw]
            rw [heqF, lintegral_indicator_one measurableSet_diagonal.compl]
            have heq_diag : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
            rw [← heq_diag,
              show ω (a + k) = ((ω (a + k)).1, (ω (a + k)).1) from Prod.ext rfl hω.symm, hdiag]
          · have heqF : (fun w : X × X ↦ F (frestrictLe (a + k) ω, w)) = fun _ ↦ 0 := by
              ext w; simp [F, frestrictLe_apply, hω]
            simp [heqF]
        simp [hzero]
      exact measure_mono_null hsub (measure_union_null (ih a) hstep0)
  have huni : {ω : ℕ → X × X | ∃ k ≤ t, (ω k).1 = (ω k).2 ∧ (ω t).1 ≠ (ω t).2} =
      ⋃ k ∈ (Finset.Iic t : Set ℕ),
        {ω | (ω k).1 = (ω k).2 ∧ (ω (k + (t - k))).1 ≠ (ω (k + (t - k))).2} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_coe, Finset.mem_Iic, exists_prop]
    exact ⟨fun ⟨k, hk, h1, h2⟩ ↦ ⟨k, hk, h1, by rwa [Nat.add_sub_of_le hk]⟩,
      fun ⟨k, hk, h1, h2⟩ ↦ ⟨k, hk, h1, by rwa [Nat.add_sub_of_le hk] at h2⟩⟩
  rw [huni, measure_biUnion_null_iff (Finset.countable_toSet _)]
  exact fun k _ ↦ hpair (t - k) k

private lemma lintegral_frestrictLe_shift_homogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) (n M : ℕ) :
    ∀ {F : (Π _ : Finset.Iic n, X × X) × (Π _ : Finset.Iic M, X × X) → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, F (frestrictLe n ω, frestrictLe M (fun i ↦ ω (n + i))) ∂homogTraj κ z =
        ∫⁻ ω, (∫⁻ η, F (frestrictLe n ω, frestrictLe M η) ∂homogTraj κ (ω n)) ∂homogTraj κ z := by
  induction M with
  | zero =>
    intro F hF
    let eq0 := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X × X)).symm
    have hinner : ∀ x : X × X, ∀ h : Π _ : Finset.Iic n, X × X,
        ∫⁻ η, F (h, frestrictLe 0 η) ∂homogTraj κ x = F (h, eq0 x) := fun x h ↦ by
      have hc : (frestrictLe 0 : (ℕ → X × X) → Π _ : Finset.Iic 0, X × X) =
          eq0 ∘ fun η ↦ η 0 := by
        ext η i
        · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
        · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
      have hmap : ∫⁻ η, F (h, eq0 (η 0)) ∂homogTraj κ x =
          ∫⁻ w, F (h, eq0 w) ∂((homogTraj κ x).map fun η ↦ η 0) :=
        (lintegral_map (hF.comp (measurable_const.prodMk eq0.measurable))
          (measurable_pi_apply 0)).symm
      rw [hc]
      change ∫⁻ η, F (h, eq0 (η 0)) ∂homogTraj κ x = F (h, eq0 x)
      rw [hmap, map_eval_homogTraj, pow_zero, Kernel.one_def, Kernel.id_apply]
      exact lintegral_dirac' _ (hF.comp (measurable_const.prodMk eq0.measurable))
    simp_rw [hinner]
    refine lintegral_congr fun ω ↦ congrArg (fun p ↦ F (frestrictLe n ω, p)) ?_
    ext i
    · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
    · cases i with | mk v hv => cases Nat.le_zero.1 (Finset.mem_Iic.1 hv); rfl
  | succ M ih =>
    intro F hF
    let F' : (Π _ : Finset.Iic n, X × X) × (Π _ : Finset.Iic M, X × X) → ℝ≥0∞ :=
      fun p ↦ ∫⁻ w, F (p.1, extendPrefix M (p.2, w)) ∂κ (p.2 ⟨M, Finset.mem_Iic.2 le_rfl⟩)
    have hF' : Measurable F' := by
      have hm : Measurable (Function.uncurry
          fun (p : (Π _ : Finset.Iic n, X × X) × (Π _ : Finset.Iic M, X × X)) (w : X × X) ↦
            F (p.1, extendPrefix M (p.2, w))) := by fun_prop
      exact hm.lintegral_kernel_prod_right
        (κ := κ.comap (fun p : (Π _ : Finset.Iic n, X × X) × (Π _ : Finset.Iic M, X × X) ↦
          p.2 ⟨M, Finset.mem_Iic.2 le_rfl⟩) ((measurable_pi_apply _).comp measurable_snd))
    let G : (Π _ : Finset.Iic (n + M), X × X) × (X × X) → ℝ≥0∞ := fun q ↦
      F ((fun i : Finset.Iic n ↦ q.1 ⟨i.1, Finset.mem_Iic.2
          ((Finset.mem_Iic.1 i.2).trans (Nat.le_add_right n M))⟩),
        extendPrefix M ((fun i : Finset.Iic M ↦ q.1 ⟨n + i.1, Finset.mem_Iic.2
          (Nat.add_le_add_left (Finset.mem_Iic.1 i.2) n)⟩), q.2))
    have hG : Measurable G := by
      have h1 : Measurable (fun q : (Π _ : Finset.Iic (n + M), X × X) × (X × X) ↦
          fun i : Finset.Iic n ↦ q.1 ⟨i.1, Finset.mem_Iic.2
            ((Finset.mem_Iic.1 i.2).trans (Nat.le_add_right n M))⟩) :=
        measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).comp measurable_fst
      have h2 : Measurable (fun q : (Π _ : Finset.Iic (n + M), X × X) × (X × X) ↦
          fun i : Finset.Iic M ↦ q.1 ⟨n + i.1, Finset.mem_Iic.2
            (Nat.add_le_add_left (Finset.mem_Iic.1 i.2) n)⟩) :=
        measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).comp measurable_fst
      exact hF.comp (h1.prodMk ((measurable_extendPrefix M).comp (h2.prodMk measurable_snd)))
    have hlhs :
        (∫⁻ ω, F (frestrictLe n ω, frestrictLe (M + 1) (fun i ↦ ω (n + i))) ∂homogTraj κ z) =
        ∫⁻ ω, G (frestrictLe (n + M) ω, ω (n + M + 1)) ∂homogTraj κ z :=
      lintegral_congr fun ω ↦ by
        simp only [G, frestrictLe_apply]
        congr 1
        refine Prod.ext rfl (funext fun i ↦ ?_)
        have hle : i.1 ≤ M + 1 := Finset.mem_Iic.1 i.2
        change ω (n + i.1) = extendPrefix M (fun i ↦ ω (n + i.1), ω (n + M + 1)) i
        by_cases hi : i.1 ≤ M
        · rw [extendPrefix_of_le hi]
        · have hi_eq : i.1 = M + 1 := by omega
          rw [extendPrefix_of_not_le hi, hi_eq, add_assoc]
    rw [hlhs, lintegral_frestrictLe_succ_homogTraj κ z (n + M) hG]
    have hlhs2 : (∫⁻ ω, (∫⁻ w, G (frestrictLe (n + M) ω, w) ∂κ (ω (n + M))) ∂homogTraj κ z) =
        ∫⁻ ω, F' (frestrictLe n ω, frestrictLe M (fun i ↦ ω (n + i))) ∂homogTraj κ z := rfl
    rw [hlhs2, ih hF']
    refine lintegral_congr fun ω ↦ ?_
    let H' : (Π _ : Finset.Iic M, X × X) × (X × X) → ℝ≥0∞ :=
      fun q ↦ F (frestrictLe n ω, extendPrefix M q)
    have hrhs_eq : (∫⁻ η, F (frestrictLe n ω, frestrictLe (M + 1) η) ∂homogTraj κ (ω n)) =
        ∫⁻ η, H' (frestrictLe M η, η (M + 1)) ∂homogTraj κ (ω n) :=
      lintegral_congr fun η ↦ by simp [H', extendPrefix_frestrictLe]
    rw [hrhs_eq, lintegral_frestrictLe_succ_homogTraj κ (ω n) M (by fun_prop)]
    rfl

/-- Disintegration of an indicator supported on prefix `≤ n` times a step-`n+1` integrand. -/
lemma lintegral_indicator_frestrictLe_succ_homogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) (n : ℕ)
    {E : Set (ℕ → X × X)} (hE_meas : MeasurableSet E)
    (hE_dep : ∀ ω ω', frestrictLe n ω = frestrictLe n ω' → (ω ∈ E ↔ ω' ∈ E))
    {F : X × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, E.indicator (fun ω ↦ F (ω (n + 1))) ω ∂homogTraj κ z =
      ∫⁻ ω, E.indicator (fun ω ↦ ∫⁻ w, F w ∂κ (ω n)) ω ∂homogTraj κ z := by
  let extN : (Π _ : Finset.Iic n, X × X) → (ℕ → X × X) :=
    fun h i ↦ if hi : i ≤ n then h ⟨i, Finset.mem_Iic.2 hi⟩ else z
  have hext_meas : Measurable extN := measurable_pi_iff.2 fun i ↦ by
    dsimp only [extN]; split_ifs with hi
    · exact measurable_pi_apply _
    · exact measurable_const
  let E_n : Set (Π _ : Finset.Iic n, X × X) := extN ⁻¹' E
  have hEn : MeasurableSet E_n := hE_meas.preimage hext_meas
  have hpre : E = frestrictLe n ⁻¹' E_n := by
    ext ω; simp only [E_n, mem_preimage]
    refine hE_dep ω (extN (frestrictLe n ω)) ?_
    ext i <;> simp [extN, frestrictLe_apply, Finset.mem_Iic.1 i.2]
  let G : (Π _ : Finset.Iic n, X × X) × (X × X) → ℝ≥0∞ := fun p ↦ E_n.indicator (fun _ ↦ F p.2) p.1
  have hG : Measurable G := by
    classical
    exact Measurable.ite (hEn.preimage measurable_fst) (hF.comp measurable_snd) measurable_const
  have hlhs : (∫⁻ ω, E.indicator (fun ω ↦ F (ω (n + 1))) ω ∂homogTraj κ z) =
      ∫⁻ ω, G (frestrictLe n ω, ω (n + 1)) ∂homogTraj κ z := by
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · have hω' : frestrictLe n ω ∈ E_n := hpre.subset hω
      simp [G, hω, hω']
    · have hω' : frestrictLe n ω ∉ E_n := fun hc ↦ hω (hpre.symm.subset hc)
      simp [G, hω, hω']
  rw [hlhs, lintegral_frestrictLe_succ_homogTraj κ z n hG]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · have hω' : frestrictLe n ω ∈ E_n := hpre.subset hω
    simp [G, hω, hω']
  · have hω' : frestrictLe n ω ∉ E_n := fun hc ↦ hω (hpre.symm.subset hc)
    simp [G, hω, hω']

/-- Strong-Markov shift identity for prefix-`n` events and `M`-horizon post-`n` integrands. -/
lemma lintegral_indicator_frestrictLe_shift_homogTraj {X : Type*} [MeasurableSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ] (z : X × X) (n M : ℕ)
    {E : Set (ℕ → X × X)} (hE_meas : MeasurableSet E)
    (hE_dep : ∀ ω ω', frestrictLe n ω = frestrictLe n ω' → (ω ∈ E ↔ ω' ∈ E))
    {g : (ℕ → X × X) → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_dep : ∀ η η', frestrictLe M η = frestrictLe M η' → g η = g η') :
    ∫⁻ ω, E.indicator (fun ω ↦ g (fun i ↦ ω (n + i))) ω ∂homogTraj κ z =
      ∫⁻ ω, E.indicator (fun ω ↦ ∫⁻ η, g η ∂homogTraj κ (ω n)) ω ∂homogTraj κ z := by
  let extN : (Π _ : Finset.Iic n, X × X) → (ℕ → X × X) :=
    fun h i ↦ if hi : i ≤ n then h ⟨i, Finset.mem_Iic.2 hi⟩ else z
  let extM : (Π _ : Finset.Iic M, X × X) → (ℕ → X × X) :=
    fun h i ↦ if hi : i ≤ M then h ⟨i, Finset.mem_Iic.2 hi⟩ else z
  have hextN : Measurable extN := measurable_pi_iff.2 fun i ↦ by
    dsimp only [extN]; split_ifs with hi
    · exact measurable_pi_apply _
    · exact measurable_const
  have hextM : Measurable extM := measurable_pi_iff.2 fun i ↦ by
    dsimp only [extM]; split_ifs with hi
    · exact measurable_pi_apply _
    · exact measurable_const
  let E_n : Set (Π _ : Finset.Iic n, X × X) := extN ⁻¹' E
  have hEn : MeasurableSet E_n := hE_meas.preimage hextN
  have hpre : E = frestrictLe n ⁻¹' E_n := by
    ext ω; simp only [E_n, mem_preimage]
    refine hE_dep ω (extN (frestrictLe n ω)) ?_
    ext i <;> simp [extN, frestrictLe_apply, Finset.mem_Iic.1 i.2]
  have hg_ext : ∀ η, g (extM (frestrictLe M η)) = g η := fun η ↦
    hg_dep _ _ (by ext i <;> simp [extM, frestrictLe_apply, Finset.mem_Iic.1 i.2])
  let G : (Π _ : Finset.Iic n, X × X) × (Π _ : Finset.Iic M, X × X) → ℝ≥0∞ :=
    fun p ↦ E_n.indicator (fun _ ↦ g (extM p.2)) p.1
  have hG : Measurable G := by
    classical
    exact Measurable.ite (hEn.preimage measurable_fst)
      (hg_meas.comp (hextM.comp measurable_snd)) measurable_const
  have hlhs : (∫⁻ ω, E.indicator (fun ω ↦ g (fun i ↦ ω (n + i))) ω ∂homogTraj κ z) =
      ∫⁻ ω, G (frestrictLe n ω, frestrictLe M (fun i ↦ ω (n + i))) ∂homogTraj κ z := by
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · have hω' : frestrictLe n ω ∈ E_n := hpre.subset hω
      simp [G, hω, hω', hg_ext]
    · have hω' : frestrictLe n ω ∉ E_n := fun hc ↦ hω (hpre.symm.subset hc)
      simp [G, hω, hω']
  rw [hlhs, lintegral_frestrictLe_shift_homogTraj κ z n M hG]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · have hω' : frestrictLe n ω ∈ E_n := hpre.subset hω
    simp [G, hω, hω', hg_ext]
  · have hω' : frestrictLe n ω ∉ E_n := fun hc ↦ hω (hpre.symm.subset hc)
    simp [G, hω, hω']

/-- First hitting time `inf {n ≥ a | ω n ∈ S}` in `ℕ∞`. -/
def nextHit {X : Type*} (a : ℕ) (S : Set (X × X))
    (ω : ℕ → X × X) : ℕ∞ := by
  classical
  exact if h : ∃ n, a ≤ n ∧ ω n ∈ S then (Nat.find h : ℕ∞) else ⊤

/-- Characterization of `nextHit a S ω = (n : ℕ∞)`. -/
lemma nextHit_eq_nat_iff {X : Type*} {a n : ℕ} {S : Set (X × X)} {ω : ℕ → X × X} :
    nextHit a S ω = (n : ℕ∞) ↔ a ≤ n ∧ ω n ∈ S ∧ ∀ j, a ≤ j → j < n → ω j ∉ S := by
  classical
  dsimp only [nextHit]; split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    exact ⟨fun ⟨⟨ha, hm⟩, hmin⟩ ↦ ⟨ha, hm, fun j hj1 hj2 hm' ↦ hmin j hj2 ⟨hj1, hm'⟩⟩,
      fun ⟨ha, hm, hno⟩ ↦ ⟨⟨ha, hm⟩, fun j hj ⟨hj1, hm'⟩ ↦ hno j hj1 hj hm'⟩⟩
  · constructor
    · intro hne; exact absurd hne.symm (ENat.natCast_ne_top n)
    · rintro ⟨ha, hm, _⟩; exact absurd ⟨n, ha, hm⟩ h

/-- Lower bound `a ≤ nextHit a S ω`. -/
lemma le_nextHit {X : Type*} (a : ℕ) (S : Set (X × X)) (ω : ℕ → X × X) :
    (a : ℕ∞) ≤ nextHit a S ω := by
  classical
  dsimp only [nextHit]; split_ifs with h
  · exact Nat.cast_le.mpr (Nat.find_spec h).1
  · exact le_top

/-- Monotonicity `nextHit 0 S ω ≤ nextHit 1 S ω`. -/
lemma nextHit_mono_start {X : Type*} (S : Set (X × X)) (ω : ℕ → X × X) :
    nextHit 0 S ω ≤ nextHit 1 S ω := by
  classical
  dsimp only [nextHit]
  by_cases h1 : ∃ n, 1 ≤ n ∧ ω n ∈ S
  · have h0 : ∃ n, 0 ≤ n ∧ ω n ∈ S := by
      obtain ⟨n, _, hm⟩ := h1; exact ⟨n, Nat.zero_le n, hm⟩
    rw [dite_eq_left h0, dite_eq_left h1]
    exact Nat.cast_le.mpr (Nat.find_min' h0 ⟨Nat.zero_le _, (Nat.find_spec h1).2⟩)
  · rw [dite_eq_right h1]; exact le_top

/-- Measurability of `nextHit a S` for measurable `S`. -/
lemma measurable_nextHit {X : Type*} [MeasurableSpace X] (a : ℕ)
    {S : Set (X × X)} (hS : MeasurableSet S) : Measurable (nextHit a S) := by
  refine measurable_to_countable' fun m ↦ ?_
  cases m with
  | top =>
    have hne : nextHit a S ⁻¹' {⊤} = (⋃ n : ℕ, {ω | nextHit a S ω = (n : ℕ∞)})ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      exact ⟨fun h n hn ↦ ENat.natCast_ne_top n (hn ▸ h),
        fun h ↦ by_contra fun hnt ↦
          let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
          h n hn.symm⟩
    rw [hne]
    refine (MeasurableSet.iUnion fun n ↦ ?_).compl
    by_cases ha : a ≤ n
    · have heq : {ω : ℕ → X × X | nextHit a S ω = (n : ℕ∞)} =
          {ω | ω n ∈ S} ∩ ⋂ j ∈ Finset.Ico a n, {ω | ω j ∉ S} := by
        ext ω; simp only [mem_ofPred_eq, nextHit_eq_nat_iff, mem_inter_iff, mem_iInter,
          Finset.mem_Ico, ha, true_and]
        exact ⟨fun ⟨hm, hno⟩ ↦ ⟨hm, fun j hjn ↦ hno j hjn.1 hjn.2⟩,
          fun ⟨hm, hno⟩ ↦ ⟨hm, fun j hj1 hj2 ↦ hno j ⟨hj1, hj2⟩⟩⟩
      rw [heq]
      exact (hS.preimage (measurable_pi_apply n)).inter
        (Finset.measurableSet_biInter _ fun j _ ↦ (hS.preimage (measurable_pi_apply j)).compl)
    · have hemp : {ω : ℕ → X × X | nextHit a S ω = (n : ℕ∞)} = ∅ := by
        ext ω; simp [nextHit_eq_nat_iff, ha]
      rw [hemp]; exact MeasurableSet.empty
  | coe n =>
    by_cases ha : a ≤ n
    · have heq : nextHit a S ⁻¹' {(n : ℕ∞)} =
          {ω | ω n ∈ S} ∩ ⋂ j ∈ Finset.Ico a n, {ω | ω j ∉ S} := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, nextHit_eq_nat_iff, mem_inter_iff,
          mem_iInter, Finset.mem_Ico, ha, true_and, mem_ofPred_eq]
        exact ⟨fun ⟨hm, hno⟩ ↦ ⟨hm, fun j hjn ↦ hno j hjn.1 hjn.2⟩,
          fun ⟨hm, hno⟩ ↦ ⟨hm, fun j hj1 hj2 ↦ hno j ⟨hj1, hj2⟩⟩⟩
      rw [heq]
      exact (hS.preimage (measurable_pi_apply n)).inter
        (Finset.measurableSet_biInter _ fun j _ ↦ (hS.preimage (measurable_pi_apply j)).compl)
    · have hemp : nextHit a S ⁻¹' {(n : ℕ∞)} = ∅ := by
        ext ω; simp [nextHit_eq_nat_iff, ha]
      rw [hemp]; exact MeasurableSet.empty

/-- Truncated first hitting time `min (nextHit a S ω) N`. -/
def truncHit {X : Type*} (a : ℕ) (S : Set (X × X))
    (ω : ℕ → X × X) (N : ℕ) : ℕ :=
  (min (nextHit a S ω) (N : ℕ∞)).toNat

/-- Unfolding formula for `truncHit`. -/
lemma truncHit_def {X : Type*} (a : ℕ) (S : Set (X × X)) (ω : ℕ → X × X) (N : ℕ) :
    truncHit a S ω N = (min (nextHit a S ω) (N : ℕ∞)).toNat :=
  rfl

/-- When `nextHit a S ω = ⊤`, `truncHit a S ω N = N`. -/
lemma truncHit_of_top {X : Type*} {a : ℕ} {S : Set (X × X)} {ω : ℕ → X × X} (N : ℕ)
    (h : nextHit a S ω = ⊤) : truncHit a S ω N = N := by
  simp [truncHit_def, h]

/-- When `nextHit a S ω = n` and `n ≤ N`, `truncHit a S ω N = n`. -/
lemma truncHit_of_coe_le {X : Type*} {a n N : ℕ} {S : Set (X × X)} {ω : ℕ → X × X}
    (h : nextHit a S ω = (n : ℕ∞)) (hn : n ≤ N) : truncHit a S ω N = n := by
  simp [truncHit_def, h, min_eq_left (Nat.cast_le.mpr hn)]

/-- Upper bound `truncHit a S ω N ≤ N`. -/
lemma truncHit_le {X : Type*} (a : ℕ) (S : Set (X × X)) (ω : ℕ → X × X) (N : ℕ) :
    truncHit a S ω N ≤ N :=
  ENat.toNat_le_of_le_natCast (min_le_right _ _)

/-- Lower bound `a ≤ truncHit a S ω N` when `a ≤ N`. -/
lemma le_truncHit {X : Type*} {a N : ℕ} (haN : a ≤ N) (S : Set (X × X))
    (ω : ℕ → X × X) : a ≤ truncHit a S ω N := by
  have hle : (a : ℕ∞) ≤ min (nextHit a S ω) (N : ℕ∞) :=
    le_min (le_nextHit a S ω) (Nat.cast_le.mpr haN)
  have hne : min (nextHit a S ω) (N : ℕ∞) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top N)).ne
  rw [truncHit, ← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]; exact hle

/-- Non-membership `ω k ∉ S` for `a ≤ k < truncHit a S ω N`. -/
lemma notMem_of_lt_truncHit {X : Type*} {a N k : ℕ} {S : Set (X × X)} {ω : ℕ → X × X}
    (hak : a ≤ k) (hk : k < truncHit a S ω N) : ω k ∉ S := by
  classical
  have hlt : (k : ℕ∞) < nextHit a S ω := by
    have hne : min (nextHit a S ω) (N : ℕ∞) ≠ ⊤ :=
      (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top N)).ne
    have h1 : (k : ℕ∞) < ((truncHit a S ω N : ℕ) : ℕ∞) := Nat.cast_lt.mpr hk
    rw [truncHit, ENat.natCast_toNat hne] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  intro hmem
  have hle : nextHit a S ω ≤ (k : ℕ∞) := by
    dsimp only [nextHit]
    split_ifs with h
    · exact Nat.cast_le.mpr (Nat.find_min' h (m := k) ⟨hak, hmem⟩)
    · exact absurd ⟨k, hak, hmem⟩ h
  exact not_le_of_gt hlt hle

/-- Monotonicity of `truncHit a S ω` in the truncation horizon. -/
lemma monotone_truncHit {X : Type*} (a : ℕ) (S : Set (X × X)) (ω : ℕ → X × X) :
    Monotone (truncHit a S ω) := fun _ _ hNM ↦
  ENat.toNat_le_toNat (min_le_min_left _ (Nat.cast_le.mpr hNM))
    (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top _)).ne

/-- Measurability of `truncHit a S · N` for measurable `S`. -/
lemma measurable_truncHit {X : Type*} [MeasurableSpace X] (a N : ℕ)
    {S : Set (X × X)} (hS : MeasurableSet S) :
    Measurable (fun ω : ℕ → X × X ↦ truncHit a S ω N) :=
  (measurable_of_countable (fun x : ℕ∞ ↦ (min x (N : ℕ∞)).toNat)).comp
    (measurable_nextHit a hS)

/-- `truncHit a S · N` depends only on the trajectory prefix `frestrictLe N ω`. -/
lemma truncHit_eq_of_frestrictLe_eq {X : Type*} (a N : ℕ) (S : Set (X × X))
    {ω ω' : ℕ → X × X} (h : frestrictLe N ω = frestrictLe N ω') :
    truncHit a S ω N = truncHit a S ω' N := by
  classical
  have heq : ∀ j ≤ N, ω j = ω' j := fun j hj ↦ by
    have := congrFun h ⟨j, Finset.mem_Iic.2 hj⟩; simpa [frestrictLe_apply] using this
  have hmin : min (nextHit a S ω) (N : ℕ∞) = min (nextHit a S ω') (N : ℕ∞) := by
    by_cases h1 : ∃ n ≤ N, a ≤ n ∧ ω n ∈ S
    · have h2 : ∃ n ≤ N, a ≤ n ∧ ω' n ∈ S := by
        obtain ⟨n, hn, ha, hm⟩ := h1; exact ⟨n, hn, ha, heq n hn ▸ hm⟩
      have hex1 : ∃ n, a ≤ n ∧ ω n ∈ S := by obtain ⟨n, _, ha, hm⟩ := h1; exact ⟨n, ha, hm⟩
      have hex2 : ∃ n, a ≤ n ∧ ω' n ∈ S := by obtain ⟨n, _, ha, hm⟩ := h2; exact ⟨n, ha, hm⟩
      have hn1 : Nat.find hex1 ≤ N := by
        obtain ⟨n, hn, ha, hm⟩ := h1; exact (Nat.find_min' hex1 (m := n) ⟨ha, hm⟩).trans hn
      have hn2 : Nat.find hex2 ≤ N := by
        obtain ⟨n, hn, ha, hm⟩ := h2; exact (Nat.find_min' hex2 (m := n) ⟨ha, hm⟩).trans hn
      have hfind : Nat.find hex1 = Nat.find hex2 := le_antisymm
        (Nat.find_min' hex1 (m := Nat.find hex2)
          ⟨(Nat.find_spec hex2).1, (heq _ hn2).symm ▸ (Nat.find_spec hex2).2⟩)
        (Nat.find_min' hex2 (m := Nat.find hex1)
          ⟨(Nat.find_spec hex1).1, heq _ hn1 ▸ (Nat.find_spec hex1).2⟩)
      have hnh1 : nextHit a S ω = (Nat.find hex1 : ℕ∞) := nextHit_eq_nat_iff.mpr
        ⟨(Nat.find_spec hex1).1, (Nat.find_spec hex1).2, fun j hj1 hj2 hm ↦
          Nat.find_min hex1 hj2 ⟨hj1, hm⟩⟩
      have hnh2 : nextHit a S ω' = (Nat.find hex2 : ℕ∞) := nextHit_eq_nat_iff.mpr
        ⟨(Nat.find_spec hex2).1, (Nat.find_spec hex2).2, fun j hj1 hj2 hm ↦
          Nat.find_min hex2 hj2 ⟨hj1, hm⟩⟩
      rw [hnh1, hnh2, hfind]
    · have h2 : ¬ ∃ n ≤ N, a ≤ n ∧ ω' n ∈ S := fun ⟨n, hn, ha, hm⟩ ↦
        h1 ⟨n, hn, ha, heq n hn ▸ hm⟩
      have hge1 : (N : ℕ∞) ≤ nextHit a S ω := by
        dsimp only [nextHit]; split_ifs with hex
        · exact Nat.cast_le.mpr (by
            by_contra! hlt
            exact h1 ⟨_, hlt.le, (Nat.find_spec hex).1, (Nat.find_spec hex).2⟩)
        · exact le_top
      have hge2 : (N : ℕ∞) ≤ nextHit a S ω' := by
        dsimp only [nextHit]; split_ifs with hex
        · exact Nat.cast_le.mpr (by
            by_contra! hlt
            exact h2 ⟨_, hlt.le, (Nat.find_spec hex).1, (Nat.find_spec hex).2⟩)
        · exact le_top
      rw [min_eq_right hge1, min_eq_right hge2]
  simp only [truncHit, hmin]

/-- Successive hit times `τ_0 = σ_1`, `τ_{k+1} = τ_k + σ_{k+2}` to `S`. -/
def visitTime {X : Type*} (S : Set (X × X)) : ℕ → (ℕ → X × X) → ℕ∞
  | 0, ω => nextHit 0 S ω
  | k + 1, ω => by
    classical
    exact if h : visitTime S k ω = ⊤ then ⊤ else
      ((visitTime S k ω).toNat : ℕ∞) + nextHit 1 S (fun i ↦ ω ((visitTime S k ω).toNat + i))

/-- Inter-visit gap times `σ_1, σ_2, ...` between successive hits of `S`. -/
def gapTime {X : Type*} (S : Set (X × X)) : ℕ → (ℕ → X × X) → ℕ∞
  | 0, ω => nextHit 0 S ω
  | k + 1, ω => by
    classical
    exact if h : visitTime S k ω = ⊤ then ⊤ else
      nextHit 1 S (fun i ↦ ω ((visitTime S k ω).toNat + i))

/-- `visitTime S (k + 1) ω = ⊤` when `visitTime S k ω = ⊤`. -/
lemma visitTime_succ_top {X : Type*} {S : Set (X × X)} {k : ℕ} {ω : ℕ → X × X}
    (h : visitTime S k ω = ⊤) : visitTime S (k + 1) ω = ⊤ := by
  classical
  dsimp only [visitTime]; exact dite_eq_left h

/-- Recursive expansion of `visitTime S (k + 1) ω` when `visitTime S k ω = n`. -/
lemma visitTime_succ_coe {X : Type*} {S : Set (X × X)} {k n : ℕ} {ω : ℕ → X × X}
    (h : visitTime S k ω = (n : ℕ∞)) :
    visitTime S (k + 1) ω = (n : ℕ∞) + nextHit 1 S (fun i ↦ ω (n + i)) := by
  classical
  have hne : visitTime S k ω ≠ ⊤ := h ▸ ENat.natCast_ne_top n
  dsimp only [visitTime]
  rw [dite_eq_right hne, h, ENat.toNat_natCast]

/-- `gapTime S (k + 1) ω = ⊤` when `visitTime S k ω = ⊤`. -/
lemma gapTime_succ_top {X : Type*} {S : Set (X × X)} {k : ℕ} {ω : ℕ → X × X}
    (h : visitTime S k ω = ⊤) : gapTime S (k + 1) ω = ⊤ := by
  classical
  dsimp only [gapTime]; exact dite_eq_left h

/-- Recursive expansion of `gapTime S (k + 1) ω` when `visitTime S k ω = n`. -/
lemma gapTime_succ_coe {X : Type*} {S : Set (X × X)} {k n : ℕ} {ω : ℕ → X × X}
    (h : visitTime S k ω = (n : ℕ∞)) :
    gapTime S (k + 1) ω = nextHit 1 S (fun i ↦ ω (n + i)) := by
  classical
  have hne : visitTime S k ω ≠ ⊤ := h ▸ ENat.natCast_ne_top n
  dsimp only [gapTime]
  rw [dite_eq_right hne, h, ENat.toNat_natCast]

/-- Additive decomposition `visitTime S (k + 1) = visitTime S k + gapTime S (k + 1)`. -/
lemma visitTime_succ_eq_add_gapTime {X : Type*} (S : Set (X × X)) (k : ℕ)
    (ω : ℕ → X × X) : visitTime S (k + 1) ω = visitTime S k ω + gapTime S (k + 1) ω := by
  by_cases hv : visitTime S k ω = ⊤
  · rw [visitTime_succ_top hv, gapTime_succ_top hv, hv, top_add]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hv
    rw [visitTime_succ_coe hn.symm, gapTime_succ_coe hn.symm, ← hn]

/-- Sum decomposition of `(visitTime S k ω).toNat` when `visitTime S k ω < ⊤`. -/
lemma visitTime_toNat_eq_sum_gapTime {X : Type*} (S : Set (X × X)) (ω : ℕ → X × X) :
    ∀ k : ℕ, visitTime S k ω < ⊤ →
      (visitTime S k ω).toNat = ∑ j ∈ Finset.range (k + 1), (gapTime S j ω).toNat := by
  intro k; induction k with
  | zero => intro _; simp [visitTime, gapTime]
  | succ k ih =>
    intro hlt
    have hk_lt : visitTime S k ω < ⊤ := by
      by_contra! htop
      rw [visitTime_succ_eq_add_gapTime, top_le_iff.mp htop, top_add] at hlt
      exact (lt_irrefl _ hlt)
    have hgap_lt : gapTime S (k + 1) ω < ⊤ := by
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hk_lt.ne
      rw [visitTime_succ_coe hn.symm] at hlt
      rw [gapTime_succ_coe hn.symm]
      exact lt_of_le_of_lt (le_add_self) hlt
    rw [visitTime_succ_eq_add_gapTime, ENat.toNat_add hk_lt.ne hgap_lt.ne, ih hk_lt,
      Finset.sum_range_succ (n := k + 1)]

/-- At any finite visit time `visitTime S k ω = n`, `ω n ∈ S`. -/
lemma visitTime_eq_nat_mem_S {X : Type*} {S : Set (X × X)} {ω : ℕ → X × X} :
    ∀ k n : ℕ, visitTime S k ω = (n : ℕ∞) → ω n ∈ S := by
  intro k; induction k with
  | zero => intro n hn; exact (nextHit_eq_nat_iff.mp hn).2.1
  | succ k _ =>
    intro n hn
    have hv_ne : visitTime S k ω ≠ ⊤ := fun ht ↦
      (ENat.natCast_ne_top n).symm ((visitTime_succ_top ht).symm.trans hn)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hv_ne
    rw [visitTime_succ_coe hm.symm] at hn
    have hg_ne : nextHit 1 S (fun i ↦ ω (m + i)) ≠ ⊤ := fun ht ↦ by
      rw [ht, add_top] at hn; exact (ENat.natCast_ne_top n).symm hn
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hg_ne
    rw [← hd, ← Nat.cast_add, Nat.cast_inj] at hn
    subst hn; exact (nextHit_eq_nat_iff.mp hd.symm).2.1

/-- Strict monotonicity `m < n` for finite successive visit times. -/
lemma visitTime_lt_of_succ_eq_nat {X : Type*} {S : Set (X × X)} {ω : ℕ → X × X} {k n : ℕ}
    (h : visitTime S (k + 1) ω = (n : ℕ∞)) : ∃ m < n, visitTime S k ω = (m : ℕ∞) := by
  have hv_ne : visitTime S k ω ≠ ⊤ := fun ht ↦
    (ENat.natCast_ne_top n).symm ((visitTime_succ_top ht).symm.trans h)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hv_ne
  rw [visitTime_succ_coe hm.symm] at h
  have hg_ne : nextHit 1 S (fun i ↦ ω (m + i)) ≠ ⊤ := fun ht ↦ by
    rw [ht, add_top] at h; exact (ENat.natCast_ne_top n).symm h
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hg_ne
  rw [← hd, ← Nat.cast_add, Nat.cast_inj] at h
  have hd1 : 1 ≤ d := (nextHit_eq_nat_iff.mp hd.symm).1
  exact ⟨m, by omega, hm.symm⟩

/-- `{ω | visitTime S k ω = n}` depends only on `frestrictLe n ω`. -/
lemma visitTime_eq_nat_of_frestrictLe_eq {X : Type*} (S : Set (X × X))
    {ω ω' : ℕ → X × X} :
    ∀ k n : ℕ, frestrictLe n ω = frestrictLe n ω' →
      (visitTime S k ω = (n : ℕ∞) ↔ visitTime S k ω' = (n : ℕ∞)) := by
  have hhit_imp : ∀ a n : ℕ, ∀ {u v : ℕ → X × X}, frestrictLe n u = frestrictLe n v →
      nextHit a S u = (n : ℕ∞) → nextHit a S v = (n : ℕ∞) := by
    intro a n u v huv hu
    have heq : ∀ j ≤ n, u j = v j := fun j hj ↦ by
      have := congrFun huv ⟨j, Finset.mem_Iic.2 hj⟩; simpa [frestrictLe_apply] using this
    rw [nextHit_eq_nat_iff] at hu ⊢
    exact ⟨hu.1, heq n le_rfl ▸ hu.2.1, fun j hj1 hj2 ↦ heq j hj2.le ▸ hu.2.2 j hj1 hj2⟩
  have himp : ∀ k n : ℕ, ∀ {u v : ℕ → X × X}, frestrictLe n u = frestrictLe n v →
      visitTime S k u = (n : ℕ∞) → visitTime S k v = (n : ℕ∞) := by
    intro k; induction k with
    | zero => intro n u v huv hu; exact hhit_imp 0 n huv hu
    | succ k ih =>
      intro n u v huv hu
      obtain ⟨m, hmn, hm⟩ := visitTime_lt_of_succ_eq_nat hu
      have hm_le : frestrictLe m u = frestrictLe m v :=
        funext fun i ↦ congrFun huv ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans hmn.le)⟩
      have hm' := ih m hm_le hm
      rw [visitTime_succ_coe hm] at hu
      rw [visitTime_succ_coe hm']
      have hg_ne : nextHit 1 S (fun i ↦ u (m + i)) ≠ ⊤ := fun ht ↦ by
        rw [ht, add_top] at hu; exact (ENat.natCast_ne_top n).symm hu
      have hdiff : nextHit 1 S (fun i ↦ u (m + i)) = ((n - m : ℕ) : ℕ∞) := by
        obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hg_ne
        rw [← hd, ← Nat.cast_add, Nat.cast_inj] at hu
        rw [← hd, ← hu, Nat.add_sub_cancel_left]
      have hshift : frestrictLe (n - m) (fun i ↦ u (m + i)) =
          frestrictLe (n - m) (fun i ↦ v (m + i)) := funext fun i ↦ by
        have hi : m + i.1 ≤ n := by have := Finset.mem_Iic.1 i.2; omega
        exact congrFun huv ⟨m + i.1, Finset.mem_Iic.2 hi⟩
      rw [hhit_imp 1 (n - m) hshift hdiff, ← Nat.cast_add, Nat.add_sub_of_le hmn.le]
  intro k n h; exact ⟨himp k n h, himp k n h.symm⟩

/-- Measurability of `{ω | visitTime S k ω = n}` for measurable `S`. -/
lemma measurableSet_visitTime_eq {X : Type*} [MeasurableSpace X] {S : Set (X × X)}
    (hS : MeasurableSet S) :
    ∀ k n : ℕ, MeasurableSet {ω : ℕ → X × X | visitTime S k ω = (n : ℕ∞)} := by
  intro k; induction k with
  | zero => intro n; exact (measurable_nextHit 0 hS) (measurableSet_singleton (n : ℕ∞))
  | succ k ih =>
    intro n
    have heq : {ω : ℕ → X × X | visitTime S (k + 1) ω = (n : ℕ∞)} =
        ⋃ m ∈ Finset.range n,
          {ω | visitTime S k ω = (m : ℕ∞)} ∩
            {ω | nextHit 1 S (fun i ↦ ω (m + i)) = ((n - m : ℕ) : ℕ∞)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop]
      constructor
      · intro h; obtain ⟨m, hmn, hm⟩ := visitTime_lt_of_succ_eq_nat h
        refine ⟨m, hmn, hm, ?_⟩
        rw [visitTime_succ_coe hm] at h
        have hg_ne : nextHit 1 S (fun i ↦ ω (m + i)) ≠ ⊤ := fun ht ↦ by
          rw [ht, add_top] at h; exact (ENat.natCast_ne_top n).symm h
        obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hg_ne
        rw [← hd, ← Nat.cast_add, Nat.cast_inj] at h
        rw [← hd, ← h, Nat.add_sub_cancel_left]
      · rintro ⟨m, hmn, hm, hg⟩
        rw [visitTime_succ_coe hm, hg, ← Nat.cast_add, Nat.add_sub_of_le hmn.le]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m _ ↦ (ih m).inter ?_
    exact ((measurable_nextHit 1 hS).comp (measurable_pi_iff.2 fun i ↦
      measurable_pi_apply (m + i))) (measurableSet_singleton _)

private lemma measurableSet_visitTime_ne_top {X : Type*} [MeasurableSpace X] {S : Set (X × X)}
    (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet {ω : ℕ → X × X | visitTime S k ω ≠ ⊤} := by
  have heq : {ω : ℕ → X × X | visitTime S k ω ≠ ⊤} =
      ⋃ n : ℕ, {ω | visitTime S k ω = (n : ℕ∞)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, ENat.ne_top_iff_exists, eq_comm]
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_visitTime_eq hS k)

/-- Measurability of `gapTime S k` for measurable `S`. -/
lemma measurable_gapTime {X : Type*} [MeasurableSpace X] {S : Set (X × X)}
    (hS : MeasurableSet S) (k : ℕ) : Measurable (gapTime S k) := by
  cases k with
  | zero => exact measurable_nextHit 0 hS
  | succ k =>
    refine measurable_to_countable' fun m ↦ ?_
    cases m with
    | top =>
      have hne : gapTime S (k + 1) ⁻¹' {⊤} =
          (⋃ n : ℕ, {ω | gapTime S (k + 1) ω = (n : ℕ∞)})ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
          not_exists]
        exact ⟨fun h n hn ↦ ENat.natCast_ne_top n (hn ▸ h),
          fun h ↦ by_contra fun hnt ↦
            let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
            h n hn.symm⟩
      rw [hne]
      refine (MeasurableSet.iUnion fun n ↦ ?_).compl
      have heq : {ω : ℕ → X × X | gapTime S (k + 1) ω = (n : ℕ∞)} =
          ⋃ m : ℕ, {ω | visitTime S k ω = (m : ℕ∞)} ∩
            {ω | nextHit 1 S (fun i ↦ ω (m + i)) = (n : ℕ∞)} := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        constructor
        · intro h
          have hv_ne : visitTime S k ω ≠ ⊤ := fun ht ↦
            (ENat.natCast_ne_top n).symm ((gapTime_succ_top ht).symm.trans h)
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hv_ne
          rw [gapTime_succ_coe hm.symm] at h; exact ⟨m, hm.symm, h⟩
        · rintro ⟨m, hm, hg⟩; rw [gapTime_succ_coe hm, hg]
      rw [heq]
      refine MeasurableSet.iUnion fun m ↦ (measurableSet_visitTime_eq hS k m).inter ?_
      exact ((measurable_nextHit 1 hS).comp (measurable_pi_iff.2 fun i ↦
        measurable_pi_apply (m + i))) (measurableSet_singleton _)
    | coe n =>
      have heq : gapTime S (k + 1) ⁻¹' {(n : ℕ∞)} =
          ⋃ m : ℕ, {ω | visitTime S k ω = (m : ℕ∞)} ∩
            {ω | nextHit 1 S (fun i ↦ ω (m + i)) = (n : ℕ∞)} := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        constructor
        · intro h
          have hv_ne : visitTime S k ω ≠ ⊤ := fun ht ↦
            (ENat.natCast_ne_top n).symm ((gapTime_succ_top ht).symm.trans h)
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hv_ne
          rw [gapTime_succ_coe hm.symm] at h; exact ⟨m, hm.symm, h⟩
        · rintro ⟨m, hm, hg⟩; rw [gapTime_succ_coe hm, hg]
      rw [heq]
      refine MeasurableSet.iUnion fun m ↦ (measurableSet_visitTime_eq hS k m).inter ?_
      exact ((measurable_nextHit 1 hS).comp (measurable_pi_iff.2 fun i ↦
        measurable_pi_apply (m + i))) (measurableSet_singleton _)


end PairChainMarkov

end Papers.arxiv_2411_17084
