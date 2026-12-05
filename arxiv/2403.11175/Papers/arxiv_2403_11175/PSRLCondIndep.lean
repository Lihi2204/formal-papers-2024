module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PosteriorVariance
public import Papers.arxiv_2403_11175.CondIndep
public import Papers.arxiv_2403_11175.PSRLProcess

/-!
# Multi-Episode Conditional Independence and Posterior Covariance Invariance for PSRL

Lean 4 formalization with standard axioms of the prior mutual-independence assumption, episode-0
prior covariance identification, multi-episode value-augmented posterior equivalence, posterior
sampling conditional independence and conditional
distribution equivalence under `augHist`, and stage-level posterior covariance invariance from
Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement
learning with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `AsmpMutualIndependence`, `priorCov`, `postCov_zero_ae_eq_priorCov`: mutual independence of
  true stage parameters and episode-0 posterior covariance identification.
- `condIndep_obsHist_θStar_algHist`, `condIndep_obsHist_θStar_algHist_U`,
  `condIndep_obsHist_θStar_ξ`, `condDistrib_θStar_aug_eq`, `condIndep_obsHist_θStar_augHist`,
  `condIndep_obsHist_θHat_augHist`, `condDistrib_θHat_eq_θStar_augHist`,
  `condIndepFun_θHat_θStar_augHist`: multi-episode conditional independence and augmented
  posterior equivalence.
- `condIndep_obsHist_θStar_other`, `condIndep_augHist_θStar_stageHist`,
  `condExp_θStar_stageHist_eq_augHist`, `condCovMatrix_stageHist_eq_postCov`,
  `condIndep_stageHist_succ_θStar_augHist_succ`, `condCovMatrix_stageHist_succ_eq_postCov`:
  posterior expectation and covariance invariance across stages within an episode.

## Source correspondence

- `sections/statement.tex`: , `\boldsymbol{\Gamma}_{1, h}`.
- `sections/analysis_perspective.tex`: ,
  .
- `appendix/prelim_proofs.tex`:  stage-level expectation invariance.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Mutual Independence Assumption and Prior Covariance -/

section MutualIndepAndPrior

/-- Assumption: the unknown stage parameters
$\theta^*_0, \ldots, \theta^*_{H-1}$ are mutually independent under `P`. -/
@[expose]
def AsmpMutualIndependence {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ProbabilityTheory.iIndepFun θStar P

/-- Definitional unfolding of `AsmpMutualIndependence`. -/
lemma asmpMutualIndependence_def {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) :
    AsmpMutualIndependence P θStar = ProbabilityTheory.iIndepFun θStar P := rfl

/-- Characterization of `AsmpMutualIndependence`. -/
@[simp, grind =]
lemma asmpMutualIndependence_iff {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) :
    AsmpMutualIndependence P θStar ↔ ProbabilityTheory.iIndepFun θStar P := Iff.rfl

/-- Prior covariance matrix $\boldsymbol{\Gamma}_{1, h} = \mathrm{Var}(\theta^*_h)$ under `P`. -/
@[expose]
def priorCov {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix (P.map (θStar h))

/-- Definitional unfolding of `priorCov`. -/
lemma priorCov_def {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    priorCov P θStar h = TauCeti.covMatrix (P.map (θStar h)) := rfl

/-- Entrywise evaluation of `priorCov`. -/
@[simp, grind =]
lemma priorCov_apply {Ω : Type*} [MeasurableSpace Ω] {H d : ℕ}
    (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (h : Fin H) (i j : Fin d) :
    priorCov P θStar h i j = cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z i,
      fun z : EuclideanSpace ℝ (Fin d) ↦ z j; P.map (θStar h)] :=
  TauCeti.covMatrix_apply (P.map (θStar h)) i j

/-- At episode `0`, the value-augmented posterior covariance equals the prior covariance a.s. -/
theorem postCov_zero_ae_eq_priorCov {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (h : Fin H) (hθ : Measurable (θStar h)) :
    postCov P θStar s a π Vhat 0 h =ᵐ[P] fun _ ↦ priorCov P θStar h := by
  refine Filter.EventuallyEq.of_eq ?_; ext ω i j
  rw [postCov_def, augHist_zero, condCovMatrix_apply]
  have h1 := congrFun (condCov_bot (μ := P) (fun ω' ↦ θStar h ω' i) (fun ω' ↦ θStar h ω' j)) ω
  have hij := congrFun (congrFun (crossCovMatrix_self_eq_covMatrix_map (μ := P)
    hθ.aemeasurable) i) j
  rw [condCov_def] at h1; rw [crossCovMatrix_apply, TauCeti.covMatrix_apply] at hij
  exact h1.trans (hij.trans (priorCov_apply P θStar h i j).symm)

end MutualIndepAndPrior

/-! ### 2. Stage-Level Filtration Helpers -/

section HistoryHelpers

private abbrev mComap {Ω α : Type*} [MeasurableSpace α] (f : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap f inferInstance
private lemma comap_le {Ω α : Type*} {m : MeasurableSpace Ω} [mα : MeasurableSpace α]
    {f : Ω → α} (hf : Measurable[m] f) : mComap f ≤ m := @Measurable.comap_le Ω α m mα f hf
private lemma comap_comp_le {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) {g : α → β} (hg : Measurable g) :
    MeasurableSpace.comap (fun ω ↦ g (f ω)) mβ ≤ MeasurableSpace.comap f mα :=
  (MeasurableSpace.comap_comp (g := f) (f := g)).symm ▸ MeasurableSpace.comap_mono hg.comap_le
private lemma comap_prodMk_le {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {m : MeasurableSpace Ω} {f : Ω → α} {g : Ω → β} (hf : MeasurableSpace.comap f mα ≤ m)
    (hg : MeasurableSpace.comap g mβ ≤ m) : mComap (fun ω ↦ (f ω, g ω)) ≤ m :=
  comap_le ((@Measurable.of_comap_le Ω α m mα f hf).prodMk
    (@Measurable.of_comap_le Ω β m mβ g hg))
private lemma comap_pi_le {Ω ι : Type*} {α : ι → Type*} [mα : ∀ i, MeasurableSpace (α i)]
    {m : MeasurableSpace Ω} {f : ∀ i, Ω → α i}
    (hf : ∀ i, MeasurableSpace.comap (f i) (mα i) ≤ m) : mComap (fun ω i ↦ f i ω) ≤ m :=
  comap_le ((@measurable_pi_iff Ω ι α m mα _).mpr fun i ↦
    @Measurable.of_comap_le Ω (α i) m (mα i) _ (hf i))
private lemma measurable_of_comap_le {Ω α : Type*} {m : MeasurableSpace Ω}
    [mα : MeasurableSpace α] {f : Ω → α} (hf : MeasurableSpace.comap f mα ≤ m) :
    Measurable[m] f := @Measurable.of_comap_le Ω α m mα f hf
private lemma condIndep_congr_left_cond {Ω : Type*} {mW₁ mW₂ mZ mB : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (heq : mW₁ = mW₂) (hm₁ : mW₁ ≤ m₀) (hm₂ : mW₂ ≤ m₀) (h : CondIndep mW₁ mZ mB hm₁ μ) :
    CondIndep mW₂ mZ mB hm₂ μ := by subst heq; exact h

private lemma comap_pi_snoc {Ω α : Type*} [MeasurableSpace α] {n : ℕ}
    (g : Ω → Fin (n + 1) → α) (g₀ : Ω → Fin n → α) (gLast : Ω → α)
    (hpre : ∀ (ω : Ω) (i : Fin n), g ω ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = g₀ ω i)
    (hlast : ∀ ω, g ω ⟨n, Nat.lt_succ_self n⟩ = gLast ω) :
    mComap g = mComap g₀ ⊔ mComap gLast := by
  refine le_antisymm (comap_pi_le fun i ↦ ?_) (sup_le (comap_pi_le fun i ↦ ?_) ?_)
  · by_cases hi : i.1 < n
    · rw [show (fun ω ↦ g ω i) = fun ω ↦ g₀ ω ⟨i.1, hi⟩ from funext fun ω ↦ hpre ω ⟨i.1, hi⟩]
      exact (comap_comp_le g₀ (measurable_pi_apply _)).trans le_sup_left
    · rw [show (fun ω ↦ g ω i) = gLast from funext fun ω ↦ (congrArg (g ω) (Fin.ext
        (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi)))).trans (hlast ω)]
      exact le_sup_right
  · rw [show (fun ω ↦ g₀ ω i) = fun ω ↦ g ω ⟨i.1, Nat.lt_succ_of_lt i.2⟩ from
      funext fun ω ↦ (hpre ω i).symm]; exact comap_comp_le g (measurable_pi_apply _)
  · rw [show gLast = fun ω ↦ g ω ⟨n, Nat.lt_succ_self n⟩ from funext fun ω ↦ (hlast ω).symm]
    exact comap_comp_le g (measurable_pi_apply _)

section ObsStageVars
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] {L H : ℕ}
  (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)

@[instance_reducible]
private def obsStage (ℓ : Fin L) (j : Fin (H + 1)) : MeasurableSpace Ω :=
  (⨆ r : {r : Fin (H + 1) // r ≤ j}, mComap (s ℓ r.1)) ⊔
    ⨆ r : {r : Fin H // r.1 < j.1}, mComap (a ℓ r.1)

private lemma s_le_obsStage (ℓ : Fin L) {r j : Fin (H + 1)} (hrj : r ≤ j) :
    mComap (s ℓ r) ≤ obsStage s a ℓ j :=
  le_sup_of_le_left (le_iSup (fun x : {x : Fin (H + 1) // x ≤ j} ↦ mComap (s ℓ x.1)) ⟨r, hrj⟩)
private lemma a_le_obsStage (ℓ : Fin L) {r : Fin H} {j : Fin (H + 1)} (hrj : r.1 < j.1) :
    mComap (a ℓ r) ≤ obsStage s a ℓ j :=
  le_sup_of_le_right (le_iSup (fun x : {x : Fin H // x.1 < j.1} ↦ mComap (a ℓ x.1)) ⟨r, hrj⟩)
private lemma obsStage_zero (ℓ : Fin L) : obsStage s a ℓ 0 = mComap (s ℓ 0) :=
  le_antisymm (sup_le (iSup_le fun r ↦ by rw [le_antisymm r.2 (Fin.zero_le _)])
    (iSup_le fun r ↦ absurd r.2 (Nat.not_lt_zero _))) (s_le_obsStage s a ℓ (Fin.zero_le 0))

private lemma obsStage_succ (ℓ : Fin L) (j : Fin H) :
    obsStage s a ℓ j.succ =
      obsStage s a ℓ j.castSucc ⊔ mComap (a ℓ j) ⊔ mComap (s ℓ j.succ) := by
  refine le_antisymm (sup_le (iSup_le fun r ↦ ?_) (iSup_le fun r ↦ ?_)) (sup_le (sup_le
    (sup_le (iSup_le fun r ↦ s_le_obsStage s a ℓ (r.2.trans (Fin.castSucc_le_succ j)))
      (iSup_le fun r ↦ a_le_obsStage s a ℓ (Nat.lt_succ_of_lt r.2)))
    (a_le_obsStage s a ℓ (Nat.lt_succ_self j.1))) (s_le_obsStage s a ℓ le_rfl))
  · by_cases hr : r.1 ≤ j.castSucc
    · exact (s_le_obsStage s a ℓ hr).trans (le_sup_left.trans le_sup_left)
    · rw [show r.1 = j.succ from Fin.ext (Nat.le_antisymm r.2 (Fin.not_le.mp hr))]
      exact le_sup_right
  · by_cases hr : r.1.1 < j.1
    · exact (a_le_obsStage s a ℓ hr).trans (le_sup_left.trans le_sup_left)
    · rw [show r.1 = j from Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ r.2) (Nat.not_lt.mp hr))]
      exact le_sup_right.trans le_sup_left

private lemma obsStage_last (ℓ : Fin L) :
    obsStage s a ℓ (Fin.last H) = mComap (obsEpMap s a ℓ) :=
  le_antisymm (sup_le (iSup_le fun r ↦ comap_comp_le (obsEpMap s a ℓ)
    ((measurable_pi_apply r.1).comp measurable_fst)) (iSup_le fun r ↦ comap_comp_le
    (obsEpMap s a ℓ) ((measurable_pi_apply r.1).comp measurable_snd))) (comap_prodMk_le
    (comap_pi_le fun r ↦ s_le_obsStage s a ℓ (Fin.le_last r))
    (comap_pi_le fun r ↦ a_le_obsStage s a ℓ r.2))
private lemma obsHist_succ (ℓ : Fin L) :
    obsHist s a ℓ.succ = obsHist s a ℓ.castSucc ⊔ mComap (obsEpMap s a ℓ) :=
  comap_pi_snoc (obsHistMap s a ℓ.succ) (obsHistMap s a ℓ.castSucc) (obsEpMap s a ℓ)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)
end ObsStageVars

private lemma obsStage_le {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] {L H : ℕ} {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A} (hs : ∀ ℓ r, Measurable (s ℓ r))
    (ha : ∀ ℓ r, Measurable (a ℓ r)) (ℓ : Fin L) (j : Fin (H + 1)) : obsStage s a ℓ j ≤ m₀ :=
  sup_le (iSup_le fun _ ↦ (hs _ _).comap_le) (iSup_le fun _ ↦ (ha _ _).comap_le)
private lemma algHist_succ {Ω 𝒰 : Type*} [MeasurableSpace 𝒰] {L : ℕ}
    (U : Fin L → Ω → 𝒰) (ℓ : Fin L) : algHist U ℓ.succ = algHist U ℓ.castSucc ⊔ mComap (U ℓ) :=
  comap_pi_snoc (algHistMap U ℓ.succ) (algHistMap U ℓ.castSucc) (U ℓ) (fun _ _ ↦ rfl) fun _ ↦ rfl

section StageVars
variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ}

private lemma a_le_stageObsMap (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱) (ℓ : Fin L) {j : Fin H} {k : Fin (H + 1)}
    (hjk : j.1 ≤ k.1) : mComap (a ℓ j) ≤ mComap (stageObsMap s a Vhat ℓ k) := by
  rintro _ ⟨u, hu, rfl⟩; let j' : Fin (k.1 + 1) := ⟨j.1, Nat.lt_succ_of_le hjk⟩
  refine ⟨{ f : (r : Fin (k.1 + 1)) → S × (Unit ⊕ A) × 𝒱 | (f j').2.1 ∈ Sum.inr '' u },
    (measurable_fst.comp measurable_snd).comp (measurable_pi_apply j')
      (MeasurableSet.inr_image hu), ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, stageObsMap_def, stageStepMap_def, j',
    dite_eq_left j.2, Sum.inr_injective.mem_set_image]
private lemma obsStage_le_stageObsMap (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱) (ℓ : Fin L)
    (h : Fin (H + 1)) : obsStage s a ℓ h ≤ mComap (stageObsMap s a Vhat ℓ h) :=
  sup_le (iSup_le fun r ↦ comap_comp_le (stageObsMap s a Vhat ℓ h) (g := fun f ↦
    (f ⟨r.1.1, lt_of_le_of_lt r.2 (Nat.lt_succ_self h.1)⟩).1)
    (measurable_fst.comp (measurable_pi_apply _)))
    (iSup_le fun r ↦ a_le_stageObsMap s a Vhat ℓ (Nat.le_of_lt r.2))
private lemma a_le_of_pi_s {evalPol : Pol → DetPolicy S A H} {π : Fin L → Ω → Pol}
    {s : Fin L → Fin (H + 1) → Ω → S} {a : Fin L → Fin H → Ω → A}
    (heval : ∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2))
    (ha_eq : ∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω))
    {m : MeasurableSpace Ω} (ℓ : Fin L) (h : Fin H)
    (hπ : mComap (π ℓ) ≤ m) (hs : mComap (s ℓ h.castSucc) ≤ m) : mComap (a ℓ h) ≤ m :=
  (show a ℓ h = fun ω ↦ (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω) from funext (ha_eq ℓ h)) ▸
    (comap_comp_le (fun ω ↦ (π ℓ ω, s ℓ h.castSucc ω)) (heval h)).trans (comap_prodMk_le hπ hs)
private lemma stageStepMap_le {s : Fin L → Fin (H + 1) → Ω → S} {a : Fin L → Fin H → Ω → A}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {m : MeasurableSpace Ω} (ℓ : Fin L) (j : Fin (H + 1))
    (hs : mComap (s ℓ j) ≤ m) (ha : ∀ hj : j.1 < H, mComap (a ℓ ⟨j.1, hj⟩) ≤ m)
    (hV : mComap (Vhat ℓ j.succ) ≤ m) : mComap (stageStepMap s a Vhat ℓ j) ≤ m := by
  rw [show stageStepMap s a Vhat ℓ j = fun ω ↦ (s ℓ j ω, (if hj : j.1 < H then
    Sum.inr (a ℓ ⟨j.1, hj⟩ ω) else Sum.inl ()), Vhat ℓ j.succ ω) from
    funext (stageStepMap_def s a Vhat ℓ j)]
  refine comap_prodMk_le hs (comap_prodMk_le ?_ hV)
  by_cases hj : j.1 < H
  · simp only [hj, ↓reduceDIte]
    exact (comap_comp_le (a ℓ ⟨j.1, hj⟩) measurable_inr).trans (ha hj)
  · simp only [hj, ↓reduceDIte]; exact comap_le (measurable_const : Measurable[m] _)
private abbrev comapOther (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    MeasurableSpace Ω := mComap (fun ω (j : {j : Fin H // j ≠ h}) ↦ θStar j.1 ω)
private lemma θStar_le_comapOther (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) {j h : Fin H}
    (hjh : j ≠ h) : mComap (θStar j) ≤ comapOther θStar h :=
  comap_comp_le (fun ω (k : {k : Fin H // k ≠ h}) ↦ θStar k.1 ω)
    (measurable_pi_apply (⟨j, hjh⟩ : {k : Fin H // k ≠ h}))
private lemma comapOther_le_θStar (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    comapOther θStar h ≤ mComap (fun ω r ↦ θStar r ω) :=
  comap_pi_le fun (k : {k : Fin H // k ≠ h}) ↦
    comap_comp_le (fun ω r ↦ θStar r ω) (measurable_pi_apply k.1)

section FullStage
variable (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)) (s : Fin L → Fin (H + 1) → Ω → S)
  (a : Fin L → Fin H → Ω → A) (U : Fin L → Ω → 𝒰) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
private def fullStageMap (ℓ : Fin L) (j : Fin H) (ω : Ω) :=
  (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω,
    U ℓ ω, stageObsMap s a Vhat ℓ j.castSucc ω)
private lemma θStar_h_le_full (ℓ : Fin L) (j h : Fin H) :
    mComap (θStar h) ≤ mComap (fullStageMap θStar s a U Vhat ℓ j) :=
  (comap_comp_le (fun ω k ↦ θStar k ω) (measurable_pi_apply h)).trans
    (comap_comp_le (fullStageMap θStar s a U Vhat ℓ j) measurable_fst)
private lemma algHist_succ_le_fullStageMap (ℓ : Fin L) (j : Fin H) :
    algHist U ℓ.succ ≤ mComap (fullStageMap θStar s a U Vhat ℓ j) := by
  let F := fullStageMap θStar s a U Vhat ℓ j; rw [algHist_succ]
  exact sup_le (comap_comp_le F (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (comap_comp_le F
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
private lemma stageObs_le_fullStageMap (ℓ : Fin L) (j : Fin H) :
    mComap (stageObsMap s a Vhat ℓ j.castSucc) ≤ mComap (fullStageMap θStar s a U Vhat ℓ j) :=
  comap_comp_le (fullStageMap θStar s a U Vhat ℓ j)
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
private lemma algOther_le_full (ℓ : Fin L) (j h : Fin H) :
    algHist U ℓ.succ ⊔ comapOther θStar h ≤ mComap (fullStageMap θStar s a U Vhat ℓ j) :=
  sup_le (algHist_succ_le_fullStageMap θStar s a U Vhat ℓ j) ((comapOther_le_θStar θStar h).trans
    (comap_comp_le (fullStageMap θStar s a U Vhat ℓ j) measurable_fst))
private lemma obsBase_stage_le_full (ℓ : Fin L) (j h : Fin H) :
    obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ ⊔ comapOther θStar h ⊔ obsStage s a ℓ j.castSucc ≤
      mComap (fullStageMap θStar s a U Vhat ℓ j) :=
  let F := fullStageMap θStar s a U Vhat ℓ j
  sup_le (sup_le (sup_le (comap_comp_le F (measurable_fst.comp measurable_snd))
    (le_sup_left.trans (algOther_le_full θStar s a U Vhat ℓ j h))) (le_sup_right.trans
      (algOther_le_full θStar s a U Vhat ℓ j h))) ((obsStage_le_stageObsMap s a Vhat ℓ
        j.castSucc).trans (stageObs_le_fullStageMap θStar s a U Vhat ℓ j))
end FullStage
end StageVars

private lemma exists_augToObsProj {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) (π : Fin L → Ω → Pol)
    (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱) (ℓ : Fin L) :
    ∃ proj : ((i : Fin ℓ.castSucc.1) → Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱)) →
        ((i : Fin ℓ.castSucc.1) → (Fin (H + 1) → S) × (Fin H → A)), Measurable proj ∧
      ∀ ω, proj (augHistMap s a π Vhat ℓ.castSucc ω) = obsHistMap s a ℓ.castSucc ω := by
  have ⟨ω₀⟩ : Nonempty Ω := by_contra fun h ↦
    by simpa [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := P)
  let projEp : Pol × ((j : Fin (H + 1)) → S × (Unit ⊕ A) × 𝒱) →
      (Fin (H + 1) → S) × (Fin H → A) := fun ep ↦
    (fun j ↦ (ep.2 j).1, fun h ↦ Sum.elim (fun _ ↦ a ℓ h ω₀) id (ep.2 h.castSucc).2.1)
  have hprojEp : Measurable projEp :=
    (Measurable.of_eval fun j ↦ measurable_fst.comp ((measurable_pi_apply j).comp
      measurable_snd)).prodMk (Measurable.of_eval fun h ↦ (measurable_const.sumElim
        measurable_id).comp ((measurable_fst.comp measurable_snd).comp
          ((measurable_pi_apply h.castSucc).comp measurable_snd)))
  refine ⟨fun f i ↦ projEp (f i), Measurable.of_eval fun i ↦ hprojEp.comp (measurable_pi_apply i),
    fun ω ↦ funext fun i ↦ Prod.ext rfl (funext fun h ↦ ?_)⟩
  simp [projEp, augHistMap_def, augEpMap_def, stageObsMap_def, stageStepMap_def,
    obsHistMap_def, obsEpMap_def, Fin.val_castSucc]

end HistoryHelpers

/-! ### 3. Multi-Episode Conditional Independence and Augmented Posterior Equivalence -/

section PSRLCondIndepMain

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  {mW mA mB mX mY mR : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace 𝒰] [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

section
variable (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
include hPSRL

private lemma θStar_le : mComap (fun ω h ↦ θStar h ω) ≤ m₀ :=
  comap_pi_le fun h ↦ (hPSRL.measurable_θStar h).comap_le

private lemma fullStageMap_le (ℓ : Fin L) (j : Fin H) :
    mComap (fullStageMap θStar s a U Vhat ℓ j) ≤ m₀ :=
  comap_prodMk_le (θStar_le hPSRL) (comap_prodMk_le (hPSRL.obsHist_le ℓ.castSucc)
    (comap_prodMk_le (hPSRL.algHist_le ℓ.castSucc) (comap_prodMk_le
      (hPSRL.measurable_U ℓ).comap_le (comap_pi_le fun k ↦ stageStepMap_le ℓ
        ⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_succ j.isLt.le)⟩ (hPSRL.measurable_s _ _).comap_le
        (fun _ ↦ (hPSRL.measurable_a _ _).comap_le) (hPSRL.measurable_Vhat _ _).comap_le))))

private lemma π_le_obs_alg_succ (ℓ : Fin L) :
    mComap (π ℓ) ≤ obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ := by
  have h := comap_le (hPSRL.measurable_π_hist_U ℓ); rwa [sup_assoc, ← algHist_succ] at h

private lemma indep_U_obs_θStar_alg (ℓ : Fin L) :
    Indep (mComap (U ℓ))
      (obsHist s a ℓ.castSucc ⊔ mComap (fun ω h ↦ θStar h ω) ⊔ algHist U ℓ.castSucc) P :=
  let fU := fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)
  indep_of_indep_of_le_right (hPSRL.indepFun_U ℓ) (sup_le (sup_le
    (comap_comp_le fU (measurable_fst.comp measurable_snd)) (comap_comp_le fU measurable_fst))
    (comap_comp_le fU (measurable_snd.comp measurable_snd)))

private lemma indep_s0_obs_θStar_alg_succ (ℓ : Fin L) :
    Indep (mComap (s ℓ 0))
      (obsHist s a ℓ.castSucc ⊔ mComap (fun ω h ↦ θStar h ω) ⊔ algHist U ℓ.succ) P := by
  let f₀ := fun ω ↦
    (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω, U ℓ ω)
  rw [algHist_succ]; exact indep_of_indep_of_le_right (hPSRL.indepFun_s_zero ℓ) (sup_le (sup_le
    (comap_comp_le f₀ (measurable_fst.comp measurable_snd)) (comap_comp_le f₀ measurable_fst))
    (sup_le (comap_comp_le f₀ (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      (comap_comp_le f₀ (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

private lemma condIndep_s_succ_given (ℓ : Fin L) (j : Fin H) (hmX : mX ≤ m₀)
    (hm₁_le : mComap (fun ω ↦ (θStar j ω, s ℓ j.castSucc ω, a ℓ j ω)) ≤ mX)
    (hm₃_ge : mX ⊔ mY ≤ mComap (fullStageMap θStar s a U Vhat ℓ j)) :
    CondIndep mX (mComap (s ℓ j.succ)) mY hmX P :=
  have hm₁ := comap_prodMk_le (hPSRL.measurable_θStar j).comap_le (comap_prodMk_le
    (hPSRL.measurable_s ℓ j.castSucc).comap_le (hPSRL.measurable_a ℓ j).comap_le)
  condIndep_of_condIndep_of_le_right (condIndep_congr_left_cond (sup_of_le_right hm₁_le)
    (sup_le hm₁ hmX) hmX (condIndep_det_cond hm₁ (hPSRL.measurable_s ℓ j.succ).comap_le
      (fullStageMap_le hPSRL ℓ j) hmX (hPSRL.condIndep_s_succ ℓ j hm₁)
      ((le_sup_left.trans hm₃_ge).trans le_sup_right))) (le_sup_right.trans hm₃_ge)

private lemma condIndep_episode_step (ℓ : Fin L) (hmA : mA ≤ m₀) (hmB : mB ≤ m₀)
    (hAB_le : mA ⊔ mB ≤ mComap (fun ω h ↦ θStar h ω) ⊔ algHist U ℓ.succ)
    (halg_le : algHist U ℓ.succ ≤ mB)
    (hsplit : ∀ j : Fin H, mComap (θStar j) ≤ mA ∨ mComap (θStar j) ≤ mB)
    (hstart : CondIndep (obsHist s a ℓ.castSucc) mA mB (hPSRL.obsHist_le ℓ.castSucc) P) :
    CondIndep (obsHist s a ℓ.succ) mA mB (hPSRL.obsHist_le ℓ.succ) P := by
  have ho := hPSRL.obsHist_le ℓ.castSucc
  have hm_st (j : Fin (H + 1)) :=
    sup_le ho (obsStage_le hPSRL.measurable_s hPSRL.measurable_a ℓ j)
  have hAB' : mA ⊔ mB ≤
      obsHist s a ℓ.castSucc ⊔ mComap (fun ω h ↦ θStar h ω) ⊔ algHist U ℓ.succ :=
    hAB_le.trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have h_all : ∀ j : Fin (H + 1),
      CondIndep (obsHist s a ℓ.castSucc ⊔ obsStage s a ℓ j) mA mB (hm_st j) P := by
    refine Fin.induction (condIndep_congr_left_cond (by rw [obsStage_zero])
      (sup_le ho (hPSRL.measurable_s ℓ 0).comap_le) (hm_st 0) (condIndep_adjoin_indep ho hmA hmB
        (hPSRL.measurable_s ℓ 0).comap_le hstart (indep_of_indep_of_le_right
          (indep_s0_obs_θStar_alg_succ hPSRL ℓ) (sup_le (sup_le (le_sup_left.trans le_sup_left)
            (le_sup_left.trans hAB')) (le_sup_right.trans hAB'))))) fun r ihr ↦ ?_
    have ha_le : mComap (a ℓ r) ≤ obsHist s a ℓ.castSucc ⊔ obsStage s a ℓ r.castSucc ⊔ mB :=
      a_le_of_pi_s hPSRL.measurable_evalPol hPSRL.a_eq ℓ r ((π_le_obs_alg_succ hPSRL ℓ).trans
        (sup_le (le_sup_left.trans le_sup_left) (halg_le.trans le_sup_right)))
        ((s_le_obsStage s a ℓ (r := r.castSucc) le_rfl).trans (le_sup_right.trans le_sup_left))
    have hmW' := sup_le (hm_st r.castSucc) (hPSRL.measurable_a ℓ r).comap_le
    have h_a := condIndep_det_cond (hm_st r.castSucc) hmA hmB
      (hPSRL.measurable_a ℓ r).comap_le ihr ha_le
    let F := fullStageMap θStar s a U Vhat ℓ r
    have hAB_r := hAB_le.trans (sup_le (comap_comp_le F measurable_fst)
      (algHist_succ_le_fullStageMap θStar s a U Vhat ℓ r))
    have h_m₃ : obsHist s a ℓ.castSucc ⊔ obsStage s a ℓ r.castSucc ⊔ mComap (a ℓ r) ⊔ mA ⊔ mB ≤
        mComap F := sup_le (sup_le (sup_le (sup_le (comap_comp_le F
      (measurable_fst.comp measurable_snd)) ((obsStage_le_stageObsMap s a Vhat ℓ r.castSucc).trans
        (stageObs_le_fullStageMap θStar s a U Vhat ℓ r))) ((a_le_stageObsMap s a Vhat ℓ (j := r)
        le_rfl).trans (stageObs_le_fullStageMap θStar s a U Vhat ℓ r)))
      (le_sup_left.trans hAB_r)) (le_sup_right.trans hAB_r)
    have hs_succ := (hPSRL.measurable_s ℓ r.succ).comap_le
    have hsa : mComap (fun ω ↦ (s ℓ r.castSucc ω, a ℓ r ω)) ≤
        obsHist s a ℓ.castSucc ⊔ obsStage s a ℓ r.castSucc ⊔ mComap (a ℓ r) :=
      comap_prodMk_le ((s_le_obsStage s a ℓ (r := r.castSucc) le_rfl).trans
        (le_sup_right.trans le_sup_left)) le_sup_right
    refine condIndep_congr_left_cond (by rw [obsStage_succ]; ac_rfl) (sup_le hmW' hs_succ)
      (hm_st r.succ) ((hsplit r).elim
        (fun hθ_A ↦ condIndep_shift_cond_of_condIndep_left hmW' hmA hmB hs_succ h_a
          (condIndep_s_succ_given hPSRL ℓ r (sup_le hmW' hmA)
            (comap_prodMk_le (hθ_A.trans le_sup_right) (hsa.trans le_sup_left)) h_m₃))
        fun hθ_B ↦ condIndep_weakUnion hmW' hmA hmB hs_succ (condIndep_contraction hmW' hmA hmB
          hs_succ h_a (condIndep_s_succ_given hPSRL ℓ r (sup_le hmW' hmB)
            (comap_prodMk_le (hθ_B.trans le_sup_right) (hsa.trans le_sup_left))
            ((sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
              (le_sup_right.trans le_sup_left)).trans h_m₃)).symm))
  exact condIndep_congr_left_cond (by rw [obsStage_last, ← obsHist_succ])
    (hm_st (Fin.last H)) (hPSRL.obsHist_le ℓ.succ) (h_all (Fin.last H))

end

/-- Value-augmented episode history map `augHistMap s a π Vhat k` is measurable under
`IsLinearMixturePSRL`. -/
lemma measurable_augHistMap
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (k : Fin (L + 1)) : Measurable (augHistMap s a π Vhat k) :=
  measurable_of_comap_le (hPSRL.augHist_le k)

/-- Conditional independence of true parameters $\Theta^*$ and algorithmic randomness history
$\mathcal{H}^u_k$ given observational history $\mathcal{H}^o_k$. -/
theorem condIndep_obsHist_θStar_algHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (k : Fin (L + 1)) :
    CondIndep (obsHist s a k) (MeasurableSpace.comap (fun ω h ↦ θStar h ω) inferInstance)
      (algHist U k) (hPSRL.obsHist_le k) P := by
  refine Fin.induction (condIndep_congr_left_cond (obsHist_zero s a).symm bot_le
    (hPSRL.obsHist_le 0) (by rw [algHist_zero]; exact condIndep_bot_right _)) (fun ℓ ih ↦ ?_) k
  refine condIndep_episode_step hPSRL ℓ (θStar_le hPSRL) (hPSRL.algHist_le ℓ.succ) le_rfl le_rfl
    (fun j ↦ Or.inl (comap_comp_le (fun ω h ↦ θStar h ω) (measurable_pi_apply j))) (by
      rw [algHist_succ]; exact condIndep_sup_right_of_indep_sup (hPSRL.obsHist_le ℓ.castSucc)
        (θStar_le hPSRL) (hPSRL.algHist_le ℓ.castSucc) (hPSRL.measurable_U ℓ).comap_le ih
        (indep_U_obs_θStar_alg hPSRL ℓ))

/-- Conditional independence of $\Theta^*$ and $(\mathcal{H}^u_\ell, U_\ell)$ given
observational history $\mathcal{H}^o_\ell$. -/
theorem condIndep_obsHist_θStar_algHist_U
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) :
    CondIndep (obsHist s a ℓ.castSucc)
      (MeasurableSpace.comap (fun ω h ↦ θStar h ω) inferInstance)
      (algHist U ℓ.castSucc ⊔ MeasurableSpace.comap (U ℓ) inferInstance)
      (hPSRL.obsHist_le ℓ.castSucc) P :=
  condIndep_sup_right_of_indep_sup (hPSRL.obsHist_le ℓ.castSucc) (θStar_le hPSRL)
    (hPSRL.algHist_le ℓ.castSucc) (hPSRL.measurable_U ℓ).comap_le
    (condIndep_obsHist_θStar_algHist hPSRL ℓ.castSucc) (indep_U_obs_θStar_alg hPSRL ℓ)

/-- Any $\sigma(\mathcal{H}^o_\ell, \mathcal{H}^u_\ell, U_\ell)$-measurable random variable $\xi$
is conditionally independent of $\Theta^*$ given $\mathcal{H}^o_\ell$. -/
theorem condIndep_obsHist_θStar_ξ {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) {ξ : Ω → 𝒵}
    (hξ : Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
      MeasurableSpace.comap (U ℓ) inferInstance] ξ) :
    CondIndep (obsHist s a ℓ.castSucc)
      (MeasurableSpace.comap (fun ω h ↦ θStar h ω) inferInstance)
      (MeasurableSpace.comap ξ inferInstance) (hPSRL.obsHist_le ℓ.castSucc) P :=
  condIndep_of_condIndep_of_le_right (condIndep_sup_left_right (hPSRL.obsHist_le ℓ.castSucc)
    (θStar_le hPSRL) (sup_le (hPSRL.algHist_le ℓ.castSucc) (hPSRL.measurable_U ℓ).comap_le)
    (condIndep_obsHist_θStar_algHist_U hPSRL ℓ)) (by rw [← sup_assoc]; exact comap_le hξ)

/-- Augmented posterior equivalence: adjoining any
$\sigma(\mathcal{H}^o_\ell, \mathcal{H}^u_\ell, U_\ell)$-measurable random variable $\xi$ to
$\mathcal{H}^o_\ell$ leaves the regular conditional distribution of $\Theta^*$ unchanged a.s. -/
theorem condDistrib_θStar_aug_eq {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) {ξ : Ω → 𝒵}
    (hξ : Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
      MeasurableSpace.comap (U ℓ) inferInstance] ξ) :
    ∀ᵐ ω ∂P,
      condDistrib (fun ω' h ↦ θStar h ω') (fun ω' ↦ (obsHistMap s a ℓ.castSucc ω', ξ ω')) P
          (obsHistMap s a ℓ.castSucc ω, ξ ω) =
        condDistrib (fun ω' h ↦ θStar h ω') (obsHistMap s a ℓ.castSucc) P
          (obsHistMap s a ℓ.castSucc ω) :=
  have hH₀ := measurable_of_comap_le (hPSRL.obsHist_le ℓ.castSucc)
  have hξ₀ := hξ.mono (sup_le (sup_le (hPSRL.obsHist_le ℓ.castSucc) (hPSRL.algHist_le ℓ.castSucc))
    (hPSRL.measurable_U ℓ).comap_le) le_rfl
  have hΘ := measurable_pi_iff.mpr hPSRL.measurable_θStar
  condDistrib_ae_eq_of_condIndep_proj hH₀ (hH₀.prodMk hξ₀) Prod.fst measurable_fst (fun _ ↦ rfl)
    hΘ (condIndep_of_condIndep_of_le_right (condIndep_sup_left_right (hPSRL.obsHist_le ℓ.castSucc)
      hΘ.comap_le hξ₀.comap_le (condIndep_obsHist_θStar_ξ hPSRL ℓ hξ))
      (comap_prodMk_le le_sup_left le_sup_right))

/-- Conditional independence of $\Theta^*$ and value-augmented history $\mathcal{H}_\ell$ given
observational history $\mathcal{H}^o_\ell$. -/
theorem condIndep_obsHist_θStar_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) :
    CondIndep (obsHist s a ℓ.castSucc)
      (MeasurableSpace.comap (fun ω h ↦ θStar h ω) inferInstance)
      (augHist s a π Vhat ℓ.castSucc) (hPSRL.obsHist_le ℓ.castSucc) P :=
  condIndep_of_condIndep_of_le_right (condIndep_sup_left_right (hPSRL.obsHist_le ℓ.castSucc)
    (θStar_le hPSRL) (hPSRL.algHist_le ℓ.castSucc)
    (condIndep_obsHist_θStar_algHist hPSRL ℓ.castSucc)) (augHist_le_obsHist_sup_algHist s a U π
    Vhat hPSRL.measurable_π_hist_U hPSRL.measurable_Vhat_hist_U ℓ.castSucc)

/-- Conditional independence of sampled parameter $\hat{\Theta}_\ell$ and value-augmented history
$\mathcal{H}_\ell$ given observational history $\mathcal{H}^o_\ell$. -/
theorem condIndep_obsHist_θHat_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) :
    CondIndep (obsHist s a ℓ.castSucc)
      (MeasurableSpace.comap (fun ω h ↦ θHat ℓ h ω) inferInstance)
      (augHist s a π Vhat ℓ.castSucc) (hPSRL.obsHist_le ℓ.castSucc) P :=
  have ho := hPSRL.obsHist_le ℓ.castSucc; have ha := hPSRL.algHist_le ℓ.castSucc
  have hu := (hPSRL.measurable_U ℓ).comap_le
  have h2 := (condIndep_sup_left_right ho (sup_le ho ha) hu (condIndep_sup_left_right ho hu ha
    (condIndep_of_indep_sup ho hu ha (indep_of_indep_of_le_right (indep_U_obs_θStar_alg hPSRL ℓ)
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)))).symm).symm
  condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left h2
    (comap_pi_le fun h ↦ comap_le (hPSRL.measurable_θHat_obs_U ℓ h)))
    (augHist_le_obsHist_sup_algHist s a U π Vhat hPSRL.measurable_π_hist_U
      hPSRL.measurable_Vhat_hist_U ℓ.castSucc)

/-- Posterior sampling distribution identity conditioned on value-augmented history
$\mathcal{H}_\ell$. -/
theorem condDistrib_θHat_eq_θStar_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) :
    condDistrib (fun ω h ↦ θHat ℓ h ω) (augHistMap s a π Vhat ℓ.castSucc) P =ᵐ[
      P.map (augHistMap s a π Vhat ℓ.castSucc)]
      condDistrib (fun ω h ↦ θStar h ω) (augHistMap s a π Vhat ℓ.castSucc) P := by
  obtain ⟨proj, hproj, hcomp⟩ := exists_augToObsProj P s a π Vhat ℓ
  have hObs := measurable_of_comap_le (hPSRL.obsHist_le ℓ.castSucc)
  have hAug := measurable_augHistMap hPSRL ℓ.castSucc
  have hmap_eq : (P.map (augHistMap s a π Vhat ℓ.castSucc)).map proj =
      P.map (obsHistMap s a ℓ.castSucc) := by
    rw [Measure.map_map hproj hAug]; exact congrArg (P.map ·) (funext hcomp)
  have hpost := hPSRL.condDistrib_θHat_eq ℓ; rw [← hmap_eq] at hpost
  filter_upwards [ae_map_condDistrib_eq_of_ae hAug proj hproj hcomp
      (condDistrib_ae_eq_of_condIndep_proj hObs hAug proj hproj hcomp
        (measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ))
        (condIndep_obsHist_θHat_augHist hPSRL ℓ)),
    ae_of_ae_map hproj.aemeasurable hpost, ae_map_condDistrib_eq_of_ae hAug proj hproj hcomp
      (condDistrib_ae_eq_of_condIndep_proj hObs hAug proj hproj hcomp
        (measurable_pi_iff.mpr hPSRL.measurable_θStar)
        (condIndep_obsHist_θStar_augHist hPSRL ℓ))] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Conditional independence of sampled parameter $\hat{\Theta}_\ell$ and true parameter
$\Theta^*$ given value-augmented history $\mathcal{H}_\ell$. -/
theorem condIndepFun_θHat_θStar_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) :
    (fun ω j ↦ θHat ℓ j ω) ⟂ᵢ[augHistMap s a π Vhat ℓ.castSucc,
      measurable_augHistMap hPSRL ℓ.castSucc; P] (fun ω j ↦ θStar j ω) :=
  have haug := hPSRL.augHist_le ℓ.castSucc; have hu := (hPSRL.measurable_U ℓ).comap_le
  have hU_sup := (condIndep_sup_left_right haug (θStar_le hPSRL) hu (condIndep_of_indep_sup haug
    hu (θStar_le hPSRL) (indep_of_indep_of_le_right (indep_U_obs_θStar_alg hPSRL ℓ) (sup_le
      ((augHist_le_obsHist_sup_algHist s a U π Vhat hPSRL.measurable_π_hist_U
        hPSRL.measurable_Vhat_hist_U ℓ.castSucc).trans (sup_le (le_sup_left.trans le_sup_left)
          le_sup_right)) (le_sup_right.trans le_sup_left)))).symm).symm
  (condIndepFun_iff_condIndep (augHist s a π Vhat ℓ.castSucc)
    (measurable_augHistMap hPSRL ℓ.castSucc).comap_le _ _ P).mpr
    (condIndep_of_condIndep_of_le_left hU_sup ((comap_pi_le fun j ↦ comap_le
      (hPSRL.measurable_θHat_obs_U ℓ j)).trans
        (sup_le_sup (obsHist_le_augHist s a π Vhat ℓ.castSucc) le_rfl)))

/-! ### 4. Posterior Covariance Invariance Under Mutual Independence -/

section
variable (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
include hPSRL

private lemma comapOther_le (h : Fin H) : comapOther θStar h ≤ m₀ :=
  comap_pi_le fun (j : {j : Fin H // j ≠ h}) ↦ (hPSRL.measurable_θStar j.1).comap_le

private lemma indep_U_with_other (ℓ : Fin L) (h : Fin H) : Indep (mComap (U ℓ))
    (obsHist s a ℓ.castSucc ⊔ mComap (θStar h) ⊔ (algHist U ℓ.castSucc ⊔ comapOther θStar h)) P :=
  indep_of_indep_of_le_right (indep_U_obs_θStar_alg hPSRL ℓ) (sup_le (sup_le
    (le_sup_left.trans le_sup_left) ((comap_comp_le (fun ω k ↦ θStar k ω)
      (measurable_pi_apply h)).trans (le_sup_right.trans le_sup_left)))
    (sup_le le_sup_right ((comapOther_le_θStar θStar h).trans (le_sup_right.trans le_sup_left))))

private lemma stageHist_le_obsStage (ℓ : Fin L) (k : Fin (H + 1)) :
    stageHist s a π Vhat ℓ k ≤ obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ ⊔ obsStage s a ℓ k := by
  have hπ_le := (π_le_obs_alg_succ hPSRL ℓ).trans (le_sup_left : _ ≤ _ ⊔ obsStage s a ℓ k)
  rw [stageHist_def]
  refine comap_prodMk_le (((augHist_le_obsHist_sup_algHist s a U π Vhat hPSRL.measurable_π_hist_U
    hPSRL.measurable_Vhat_hist_U ℓ.castSucc).trans (sup_le_sup le_rfl
      (algHist_mono U (Nat.le_succ ℓ.1)))).trans le_sup_left)
    (comap_prodMk_le hπ_le (comap_pi_le fun j ↦ ?_))
  have hsj : mComap (s ℓ ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.2))⟩) ≤
      obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ ⊔ obsStage s a ℓ k :=
    (s_le_obsStage s a ℓ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.2))).trans le_sup_right
  exact stageStepMap_le ℓ _ hsj (fun hj ↦ if hjk : j.1 < k.1 then
    (a_le_obsStage s a ℓ hjk).trans le_sup_right else a_le_of_pi_s hPSRL.measurable_evalPol
      hPSRL.a_eq ℓ ⟨j.1, hj⟩ hπ_le hsj) ((comap_le (hPSRL.measurable_Vhat_hist_U ℓ _)).trans
        ((by rw [sup_assoc, ← algHist_succ] : obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
          mComap (U ℓ) ≤ obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ).trans le_sup_left))

private lemma stageHist_succ_le (ℓ : Fin L) (j : Fin H) :
    stageHist s a π Vhat ℓ j.succ ≤
      stageHist s a π Vhat ℓ j.castSucc ⊔ algHist U ℓ.succ ⊔ mComap (s ℓ j.succ) := by
  have hπ_le : mComap (π ℓ) ≤
      stageHist s a π Vhat ℓ j.castSucc ⊔ algHist U ℓ.succ ⊔ mComap (s ℓ j.succ) :=
    (comap_le (measurable_pi_stageHist s a π Vhat ℓ j.castSucc)).trans
      (le_sup_left.trans le_sup_left)
  rw [stageHist_def]; refine comap_prodMk_le ((augHist_le_stageHist s a π Vhat ℓ j.castSucc).trans
    (le_sup_left.trans le_sup_left)) (comap_prodMk_le hπ_le ?_)
  change mComap (stageObsMap s a Vhat ℓ j.succ) ≤ _
  rw [comap_pi_snoc (stageObsMap s a Vhat ℓ j.succ) (stageObsMap s a Vhat ℓ j.castSucc)
    (stageStepMap s a Vhat ℓ j.succ) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  refine sup_le ((comap_comp_le (stageHistMap s a π Vhat ℓ j.castSucc)
    (measurable_snd.comp measurable_snd)).trans (le_sup_left.trans le_sup_left))
    (stageStepMap_le ℓ j.succ le_sup_right (fun hj ↦ a_le_of_pi_s hPSRL.measurable_evalPol
      hPSRL.a_eq ℓ ⟨j.succ.1, hj⟩ hπ_le le_sup_right) ((comap_le (hPSRL.measurable_Vhat_hist_U
        ℓ _)).trans (le_trans (by
          rw [sup_assoc, ← algHist_succ]
          exact sup_le_sup ((obsHist_le_augHist s a π Vhat ℓ.castSucc).trans
            (augHist_le_stageHist s a π Vhat ℓ j.castSucc)) le_rfl) le_sup_left)))

private lemma stageHist_le_obsBase_stage (ℓ : Fin L) (h : Fin H) :
    stageHist s a π Vhat ℓ h.castSucc ≤ obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ ⊔
      comapOther θStar h ⊔ obsStage s a ℓ h.castSucc :=
  (stageHist_le_obsStage hPSRL ℓ h.castSucc).trans (sup_le (sup_le
    ((le_sup_left.trans le_sup_left).trans le_sup_left)
    ((le_sup_right.trans le_sup_left).trans le_sup_left)) le_sup_right)

private lemma stageHist_le_full (ℓ : Fin L) (j : Fin H) :
    stageHist s a π Vhat ℓ j.castSucc ≤ mComap (fullStageMap θStar s a U Vhat ℓ j) :=
  (stageHist_le_obsBase_stage hPSRL ℓ j).trans (obsBase_stage_le_full θStar s a U Vhat ℓ j j)

private lemma condIndep_step_U_other (ℓ : Fin L) (h : Fin H)
    (hprev : CondIndep (obsHist s a ℓ.castSucc) (mComap (θStar h))
      (algHist U ℓ.castSucc ⊔ comapOther θStar h) (hPSRL.obsHist_le ℓ.castSucc) P) :
    CondIndep (obsHist s a ℓ.castSucc) (mComap (θStar h))
      (algHist U ℓ.succ ⊔ comapOther θStar h) (hPSRL.obsHist_le ℓ.castSucc) P := by
  have h1 := condIndep_sup_right_of_indep_sup (hPSRL.obsHist_le ℓ.castSucc)
    (hPSRL.measurable_θStar h).comap_le (sup_le (hPSRL.algHist_le ℓ.castSucc)
      (comapOther_le hPSRL h)) (hPSRL.measurable_U ℓ).comap_le hprev
    (indep_U_with_other hPSRL ℓ h)
  rwa [show algHist U ℓ.castSucc ⊔ comapOther θStar h ⊔ mComap (U ℓ) =
    algHist U ℓ.succ ⊔ comapOther θStar h from by rw [algHist_succ]; ac_rfl] at h1

private lemma condIndep_contract_s_succ (ℓ : Fin L) {j h : Fin H} (hjh : j ≠ h) (hmW : mW ≤ m₀)
    (hmR : mR ≤ m₀) (h_ci : CondIndep mW (mComap (θStar h)) mR hmW P)
    (hother : comapOther θStar h ≤ mR) (hs_le : mComap (s ℓ j.castSucc) ≤ mW ⊔ mR)
    (ha_le : mComap (a ℓ j) ≤ mW ⊔ mR)
    (hmW_full : mW ≤ mComap (fullStageMap θStar s a U Vhat ℓ j))
    (hmR_full : mR ≤ mComap (fullStageMap θStar s a U Vhat ℓ j)) :
    CondIndep mW (mComap (θStar h)) (mR ⊔ mComap (s ℓ j.succ)) hmW P :=
  condIndep_contraction hmW (hPSRL.measurable_θStar h).comap_le hmR
    (hPSRL.measurable_s ℓ j.succ).comap_le h_ci (condIndep_s_succ_given hPSRL ℓ j
      (sup_le hmW hmR) (comap_prodMk_le ((θStar_le_comapOther θStar hjh).trans (hother.trans
        le_sup_right)) (comap_prodMk_le hs_le ha_le))
      (sup_le (sup_le hmW_full hmR_full) (θStar_h_le_full θStar s a U Vhat ℓ j h))).symm

end

/-- Conditional independence of $\theta^*_h$ and $(\mathcal{H}^u_k, \theta^*_{-h})$ given
observational history $\mathcal{H}^o_k$ under `AsmpMutualIndependence`. -/
theorem condIndep_obsHist_θStar_other
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (k : Fin (L + 1)) (h : Fin H) :
    CondIndep (obsHist s a k) (MeasurableSpace.comap (θStar h) inferInstance)
      (algHist U k ⊔
        MeasurableSpace.comap (fun ω (j : {j : Fin H // j ≠ h}) ↦ θStar j.1 ω) inferInstance)
      (hPSRL.obsHist_le k) P := by
  have hmθh := (hPSRL.measurable_θStar h).comap_le
  refine Fin.induction ?_ (fun ℓ ih ↦ condIndep_episode_step hPSRL ℓ hmθh
      (sup_le (hPSRL.algHist_le ℓ.succ) (comapOther_le hPSRL h))
      (sup_le ((comap_comp_le (fun ω j ↦ θStar j ω) (measurable_pi_apply h)).trans le_sup_left)
        (sup_le le_sup_right ((comapOther_le_θStar θStar h).trans le_sup_left))) le_sup_left
      (fun j ↦ if hj : j = h then Or.inl (hj ▸ le_rfl)
        else Or.inr ((θStar_le_comapOther θStar hj).trans le_sup_right))
      (condIndep_step_U_other hPSRL ℓ h ih)) k
  refine condIndep_congr_left_cond (obsHist_zero s a).symm bot_le (hPSRL.obsHist_le 0) ?_
  rw [algHist_zero, bot_sup_eq]
  exact condIndep_bot_of_indep hmθh (comapOther_le hPSRL h) (indep_of_indep_of_le_left
    ((asmpMutualIndependence_iff P θStar |>.mp hIndep).indepFun_set {h} {j : Fin H | j ≠ h}
      (Set.disjoint_singleton_left.mpr (by simp)) hPSRL.measurable_θStar)
    (comap_comp_le (fun ω (i : ({h} : Set (Fin H))) ↦ θStar i.1 ω)
      (measurable_pi_apply (⟨h, rfl⟩ : ({h} : Set (Fin H))))))

private lemma condIndep_obsHist_θStar_stageHist_aux
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H) :
    CondIndep (obsHist s a ℓ.castSucc) (mComap (θStar h))
      (obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ ⊔ comapOther θStar h ⊔ obsStage s a ℓ h.castSucc)
      (hPSRL.obsHist_le ℓ.castSucc) P := by
  let base : Unit → MeasurableSpace Ω :=
    fun _ ↦ obsHist s a ℓ.castSucc ⊔ algHist U ℓ.succ ⊔ comapOther θStar h
  have ho := hPSRL.obsHist_le ℓ.castSucc; have hmθh := (hPSRL.measurable_θStar h).comap_le
  have hmBase := sup_le (sup_le ho (hPSRL.algHist_le ℓ.succ)) (comapOther_le hPSRL h)
  have hstep : ∀ (r : ℕ) (_ : r ≤ h.1), CondIndep (obsHist s a ℓ.castSucc) (mComap (θStar h))
      (base () ⊔ obsStage s a ℓ ⟨r, by omega⟩) ho P := by
    intro r; induction r with
    | zero =>
      intro _; change CondIndep _ _ (_ ⊔ obsStage s a ℓ 0) _ _; rw [obsStage_zero]
      exact condIndep_sup_right_of_indep_sup ho hmθh hmBase (hPSRL.measurable_s ℓ 0).comap_le (by
          dsimp [base]; rw [sup_assoc]
          exact condIndep_sup_left_right ho hmθh (sup_le (hPSRL.algHist_le ℓ.succ)
            (comapOther_le hPSRL h)) (condIndep_step_U_other hPSRL ℓ h
              (condIndep_obsHist_θStar_other hPSRL hIndep ℓ.castSucc h)))
        (indep_of_indep_of_le_right (indep_s0_obs_θStar_alg_succ hPSRL ℓ) (sup_le (sup_le
          (le_sup_left.trans le_sup_left) ((comap_comp_le (fun ω k ↦ θStar k ω)
            (measurable_pi_apply h)).trans (le_sup_right.trans le_sup_left))) (sup_le (sup_le
            (le_sup_left.trans le_sup_left) le_sup_right) ((comapOther_le_θStar θStar h).trans
              (le_sup_right.trans le_sup_left)))))
    | succ r ihr =>
      intro hr; let j : Fin H := ⟨r, by omega⟩
      have ha_le : mComap (a ℓ j) ≤ base () ⊔ obsStage s a ℓ j.castSucc :=
        a_le_of_pi_s hPSRL.measurable_evalPol hPSRL.a_eq ℓ j
          ((π_le_obs_alg_succ hPSRL ℓ).trans (le_sup_left.trans le_sup_left))
          ((s_le_obsStage s a ℓ (r := j.castSucc) le_rfl).trans le_sup_right)
      have hcontr := condIndep_contract_s_succ hPSRL ℓ (Fin.ne_of_val_ne (by dsimp [j]; omega)) ho
        (sup_le hmBase (obsStage_le hPSRL.measurable_s hPSRL.measurable_a ℓ j.castSucc))
        (ihr (by omega)) (le_sup_right.trans le_sup_left)
        ((s_le_obsStage s a ℓ (r := j.castSucc) le_rfl).trans (le_sup_right.trans le_sup_right))
        (ha_le.trans le_sup_right) (comap_comp_le (fullStageMap θStar s a U Vhat ℓ j)
          (measurable_fst.comp measurable_snd)) (obsBase_stage_le_full θStar s a U Vhat ℓ j h)
      rwa [show base () ⊔ obsStage s a ℓ ⟨r + 1, by omega⟩ =
          (base () ⊔ obsStage s a ℓ j.castSucc ⊔ mComap (a ℓ j)) ⊔ mComap (s ℓ j.succ) from by
        rw [show (⟨r + 1, by omega⟩ : Fin (H + 1)) = j.succ from rfl, obsStage_succ]; ac_rfl,
        sup_of_le_left ha_le]
  exact hstep h.1 le_rfl

/-- Conditional independence of $\theta^*_h$ and stage history $\mathcal{H}_{\ell, h}$ given
value-augmented episode history $\mathcal{H}_\ell$ under `AsmpMutualIndependence`. -/
theorem condIndep_augHist_θStar_stageHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H) :
    CondIndep (augHist s a π Vhat ℓ.castSucc) (MeasurableSpace.comap (θStar h) inferInstance)
      (stageHist s a π Vhat ℓ h.castSucc) (hPSRL.augHist_le ℓ.castSucc) P :=
  condIndep_congr_left_cond (sup_of_le_right (obsHist_le_augHist s a π Vhat ℓ.castSucc))
    (sup_le (hPSRL.obsHist_le ℓ.castSucc) (hPSRL.augHist_le ℓ.castSucc))
    (hPSRL.augHist_le ℓ.castSucc) (condIndep_det_cond (hPSRL.obsHist_le ℓ.castSucc)
      (hPSRL.measurable_θStar h).comap_le (hPSRL.stageHist_le ℓ h.castSucc)
      (hPSRL.augHist_le ℓ.castSucc) (condIndep_of_condIndep_of_le_right
        (condIndep_obsHist_θStar_stageHist_aux hPSRL hIndep ℓ h)
        (stageHist_le_obsBase_stage hPSRL ℓ h))
      ((augHist_le_stageHist s a π Vhat ℓ h.castSucc).trans le_sup_right))

/-- Coordinatewise posterior expectation invariance across stages `h.castSucc` in episode `ℓ`. -/
theorem condExp_θStar_coord_stageHist_eq_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H) (i : Fin d)
    (hθ_int : Integrable (fun ω ↦ θStar h ω i) P) :
    P[fun ω ↦ θStar h ω i | stageHist s a π Vhat ℓ h.castSucc] =ᵐ[P]
      P[fun ω ↦ θStar h ω i | augHist s a π Vhat ℓ.castSucc] := by
  have hce := condExp_eq_of_condIndep (hPSRL.augHist_le ℓ.castSucc)
    (hPSRL.measurable_θStar h).comap_le (hPSRL.stageHist_le ℓ h.castSucc)
    (condIndep_augHist_θStar_stageHist hPSRL hIndep ℓ h) ((EuclideanSpace.proj (𝕜 := ℝ)
      i).continuous.measurable.comp (comap_measurable _)).stronglyMeasurable hθ_int
  rwa [sup_of_le_right (augHist_le_stageHist s a π Vhat ℓ h.castSucc)] at hce

/-- Posterior expectation invariance: $\mathbb{E}[\theta^*_h \mid \mathcal{H}_{\ell, h}] =
\mathbb{E}[\theta^*_h \mid \mathcal{H}_\ell]$ a.s. under `AsmpMutualIndependence`. -/
theorem condExp_θStar_stageHist_eq_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H)
    (hθ_int : Integrable (θStar h) P) :
    P[θStar h | stageHist s a π Vhat ℓ h.castSucc] =ᵐ[P]
      P[θStar h | augHist s a π Vhat ℓ.castSucc] := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm
        (m := stageHist s a π Vhat ℓ h.castSucc) hθ_int,
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm
        (m := augHist s a π Vhat ℓ.castSucc) hθ_int,
      condExp_θStar_coord_stageHist_eq_augHist hPSRL hIndep ℓ h i
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hθ_int)] with ω ha hb hc
    exact ha.trans (hc.trans hb.symm)] with ω hω
  ext i; exact hω i

/-- Posterior covariance invariance at stage `h`: $\mathrm{Var}(\theta^*_h \mid
\mathcal{H}_{\ell, h}) = \boldsymbol{\Gamma}_{\ell, h}$ a.s. under `AsmpMutualIndependence`. -/
theorem condCovMatrix_stageHist_eq_postCov
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H)
    (hθ_lp : MemLp (θStar h) 2 P) :
    condCovMatrix P (stageHist s a π Vhat ℓ h.castSucc) (θStar h) (θStar h) =ᵐ[P]
      postCov P θStar s a π Vhat ℓ.castSucc h := by
  filter_upwards [condCovMatrix_ae_eq_of_condIndep (augHist_le_stageHist s a π Vhat ℓ h.castSucc)
    (hPSRL.stageHist_le ℓ h.castSucc) (hPSRL.measurable_θStar h) hθ_lp
    (condIndep_augHist_θStar_stageHist hPSRL hIndep ℓ h)] with ω hω
  rw [hω, postCov_def]

/-- Conditional independence of $\theta^*_h$ and $\mathcal{H}_{\ell + 1}$ given
$\mathcal{H}_{\ell, h + 1}$ under `AsmpMutualIndependence`. -/
theorem condIndep_stageHist_succ_θStar_augHist_succ
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H) :
    CondIndep (stageHist s a π Vhat ℓ h.succ) (MeasurableSpace.comap (θStar h) inferInstance)
      (augHist s a π Vhat ℓ.succ) (hPSRL.stageHist_le ℓ h.succ) P := by
  let st := stageHist s a π Vhat ℓ
  let R : Unit → MeasurableSpace Ω := fun _ ↦ algHist U ℓ.succ ⊔ comapOther θStar h
  have hmθh := (hPSRL.measurable_θStar h).comap_le; have ho := hPSRL.obsHist_le ℓ.castSucc
  have hs := hPSRL.stageHist_le ℓ h.castSucc; have hss := hPSRL.stageHist_le ℓ h.succ
  have hmB := sup_le (hPSRL.algHist_le ℓ.succ) (comapOther_le hPSRL h)
  have hs_succ := (hPSRL.measurable_s ℓ h.succ).comap_le
  have h_cast_mB := condIndep_congr_left_cond (sup_of_le_right
    ((obsHist_le_augHist s a π Vhat ℓ.castSucc).trans (augHist_le_stageHist s a π Vhat ℓ
      h.castSucc))) (sup_le ho hs) hs (condIndep_weakUnion ho hmθh hmB hs (by
        rw [sup_comm]; exact condIndep_of_condIndep_of_le_right
          (condIndep_obsHist_θStar_stageHist_aux hPSRL hIndep ℓ h)
          (sup_le (stageHist_le_obsBase_stage hPSRL ℓ h)
            (sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left)
              (le_sup_right.trans le_sup_left)))))
  have hshift := condIndep_shift_cond_of_condIndep_left hs hmθh hmB hs_succ h_cast_mB
    (condIndep_s_succ_given hPSRL ℓ h (sup_le hs hmθh) (comap_prodMk_le le_sup_right
      (comap_prodMk_le ((comap_le (measurable_s_stageHist s a π Vhat ℓ (j := h.castSucc)
          le_rfl)).trans le_sup_left)
        ((comap_le (measurable_a_stageHist_castSucc s a π Vhat ℓ h)).trans le_sup_left)))
      (sup_le (sup_le (stageHist_le_full hPSRL ℓ h) (θStar_h_le_full θStar s a U Vhat ℓ h h))
        (algOther_le_full θStar s a U Vhat ℓ h h)))
  have h_hsucc_sup := condIndep_sup_left_right hss hmθh hmB (condIndep_congr_left_cond
    (sup_of_le_right (sup_le (stageHist_mono s a π Vhat ℓ (Fin.castSucc_le_succ h)) (comap_le
      (measurable_s_stageHist s a π Vhat ℓ (j := h.succ) le_rfl)))) (sup_le (sup_le hs hs_succ)
      hss) hss (condIndep_det_cond (sup_le hs hs_succ) hmθh hmB hss hshift ((stageHist_succ_le
        hPSRL ℓ h).trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
          (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_left)))))
  have h_tail : ∀ (r : ℕ) (_ : h.1 + 1 ≤ r) (hr_hi : r ≤ H), CondIndep (st h.succ)
      (mComap (θStar h)) (st ⟨r, Nat.lt_succ_of_le hr_hi⟩ ⊔ R ()) hss P := by
    refine Nat.le_induction (fun _ ↦ h_hsucc_sup) (fun r hr ihr hr_hi ↦ ?_)
    let j : Fin H := ⟨r, hr_hi⟩
    refine condIndep_of_condIndep_of_le_right (condIndep_contract_s_succ hPSRL ℓ
      (Fin.ne_of_val_ne (by dsimp [j]; omega)) hss (sup_le (hPSRL.stageHist_le ℓ j.castSucc) hmB)
      (ihr (by omega)) (le_sup_right.trans le_sup_right) ((comap_le (measurable_s_stageHist s a π
        Vhat ℓ (j := j.castSucc) le_rfl)).trans (le_sup_left.trans le_sup_right)) ((comap_le
        (measurable_a_stageHist_castSucc s a π Vhat ℓ j)).trans (le_sup_left.trans le_sup_right))
      ((stageHist_mono s a π Vhat ℓ (Fin.mk_le_mk.mpr hr)).trans (stageHist_le_full hPSRL ℓ j))
      (sup_le (stageHist_le_full hPSRL ℓ j) (algOther_le_full θStar s a U Vhat ℓ j h))) ?_
    rw [show (⟨r + 1, Nat.lt_succ_of_le hr_hi⟩ : Fin (H + 1)) = j.succ from rfl]
    exact sup_le ((stageHist_succ_le hPSRL ℓ j).trans (sup_le (sup_le (le_sup_left.trans
      le_sup_left) ((le_sup_left.trans le_sup_right).trans le_sup_left)) le_sup_right))
      (le_sup_right.trans le_sup_left)
  have h_aug := condIndep_of_condIndep_of_le_right (h_tail H h.isLt le_rfl) le_sup_left
  dsimp [st] at h_aug
  rwa [show (⟨H, Nat.lt_succ_of_le (le_refl H)⟩ : Fin (H + 1)) = Fin.last H from rfl,
    stageHist_last] at h_aug

/-- Posterior covariance invariance at stage `h.succ`: $\mathrm{Var}(\theta^*_h \mid
\mathcal{H}_{\ell, h+1}) = \boldsymbol{\Gamma}_{\ell+1, h}$ a.s. under
`AsmpMutualIndependence`. -/
theorem condCovMatrix_stageHist_succ_eq_postCov
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H)
    (hθ_lp : MemLp (θStar h) 2 P) :
    condCovMatrix P (stageHist s a π Vhat ℓ h.succ) (θStar h) (θStar h) =ᵐ[P]
      postCov P θStar s a π Vhat ℓ.succ h := by
  filter_upwards [condCovMatrix_ae_eq_of_condIndep
    ((stageHist_mono s a π Vhat ℓ (Fin.le_last h.succ)).trans_eq (stageHist_last s a π Vhat ℓ))
    (hPSRL.augHist_le ℓ.succ) (hPSRL.measurable_θStar h) hθ_lp
    (condIndep_stageHist_succ_θStar_augHist_succ hPSRL hIndep ℓ h)] with ω hω
  rw [← hω, postCov_def]

end PSRLCondIndepMain

end Papers.arxiv_2403_11175

end
