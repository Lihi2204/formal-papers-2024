module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v1),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.Defs
public import PaperLib.Optimization.Minimax.SionMinimax

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Compactness.Compact
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Supervised Misspecified Batch Learning and Universal Mixture Regret

Formalization of Section V-B (`Supervised Batch Learning`, Theorem 6,
`main.tex:819-941`) of `arXiv:2405.07252v1`.

## Formalization Notes

* Equation (51) (`main.tex:840`) prints $P_\phi(y_N)$ for $P_\phi(y_N \mid x_N)$ and line 915
  prints $P_\phi(y^{N-1} \mid y^{N-1})$ for $P_\phi(y^{N-1} \mid x^{N-1})$; the formalization
  uses the intended conditional factors matching lines 833--834 and 862.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2405_07252

section SupervisedDefs
variable {X Y : Type*}

private lemma prod_fin_eq_prefix_mul_last {M : Type*} [CommMonoid M] {N : ℕ} (hN : 1 ≤ N)
    (f : Fin N → M) : (∏ i : Fin N, f i) =
      (∏ i : Fin (N - 1), f ⟨i.1, by omega⟩) * f ⟨N - 1, by omega⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Fin.prod_univ_castSucc f]; rfl

private lemma prod_prefix_snocSeq {M : Type*} [CommMonoid M] {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → X) (P : X → Y → M) (u : Fin (N - 1) → Y) (z : Y) :
    (∏ i : Fin (N - 1), P (x ⟨i.1, by omega⟩) (snocSeq hN u z ⟨i.1, by omega⟩)) =
      ∏ i : Fin (N - 1), P (x ⟨i.1, by omega⟩) (u i) :=
  Finset.prod_congr rfl fun i _ ↦ by simp [snocSeq_def, i.2]

private lemma prod_fin_snocSeq {N : ℕ} (hN : 1 ≤ N) (x : Fin N → X) (P : X → PMF Y)
    (u : Fin (N - 1) → Y) (z : Y) : (∏ i : Fin N, P (x i) (snocSeq hN u z i)) =
      (∏ i : Fin (N - 1), P (x ⟨i.1, by omega⟩) (u i)) * P (testOutcome hN x) z := by
  rw [prod_fin_eq_prefix_mul_last hN (fun i ↦ P (x i) (snocSeq hN u z i)),
    prod_prefix_snocSeq hN x (fun a b ↦ P a b) u z]
  congr 1; rw [← testOutcome_def hN (snocSeq hN u z), testOutcome_snocSeq]; rfl

private lemma pmf_bind_map_eq_single {α β γ : Type*} (P : PMF α) (f : α → PMF β)
    (g : α → β → γ) {a : α} {b : β} {c : γ}
    (hinv : ∀ a' b', g a' b' = c → a' = a ∧ b' = b) (hg : g a b = c) :
    (P.bind fun a' ↦ (f a').map (g a')) c = P a * f a b := by
  classical
  rw [PMF.bind_apply]
  refine (tsum_eq_single a fun a' ha' ↦ mul_eq_zero_of_right _ (PMF.map_apply _ _ _ ▸
    tsum_eq_zero_iff.mpr fun b' ↦ ite_eq_right fun h ↦
      False.elim (ha' (hinv a' b' h.symm).1))).trans ?_
  rw [PMF.map_apply]; congr 1
  exact (tsum_eq_single b fun b' hb' ↦ ite_eq_right fun h ↦
    False.elim (hb' (hinv a b' h.symm).2)).trans (by simp [hg])

private lemma sum_prior_toReal_eq_one {α : Type*} {p : PMF α} (hp : p.support.Finite) :
    ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
  classical
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), (tsum_eq_sum (s := hp.toFinset)
    fun x hx ↦ by by_contra h; exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr
      h))).symm.trans p.tsum_coe, ENNReal.toReal_one]

private lemma priorExpectation_ne_top_of_forall {α : Type*} {p : PMF α} (hp : p.support.Finite)
    {g : α → ℝ≥0∞} (hg : ∀ a ∈ hp.toFinset, g a ≠ ∞) : priorExpectation p g ≠ ∞ :=
  (priorExpectation_eq_sum p hp g) ▸ ENNReal.sum_ne_top.mpr fun a ha ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (hg a ha)

private lemma toReal_priorExpectation {α : Type*} {p : PMF α} (hp : p.support.Finite)
    {g : α → ℝ≥0∞} (hg : ∀ a ∈ hp.toFinset, g a ≠ ∞) :
    (priorExpectation p g).toReal = ∑ a ∈ hp.toFinset, (p a).toReal * (g a).toReal := by
  rw [priorExpectation_eq_sum p hp, ENNReal.toReal_sum fun a ha ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (hg a ha)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- I.i.d. feature sequence distribution $P(x^N) = \prod_{n=1}^N P(x_n)$ (`main.tex:821`). -/
@[expose] def iidFeaturePMF [Fintype X] (N : ℕ) (PX : PMF X) : PMF (Fin N → X) :=
  PMF.ofFintype (fun x : Fin N → X ↦ ∏ i : Fin N, PX (x i))
    ((Fintype.prod_sum fun (_ : Fin N) a ↦ PX a).symm.trans
      (Finset.prod_eq_one fun _ _ ↦ (tsum_fintype _).symm.trans PX.tsum_coe))
lemma iidFeaturePMF_def [Fintype X] (N : ℕ) (PX : PMF X) : iidFeaturePMF N PX =
    PMF.ofFintype (fun x : Fin N → X ↦ ∏ i : Fin N, PX (x i))
      ((Fintype.prod_sum fun (_ : Fin N) a ↦ PX a).symm.trans
        (Finset.prod_eq_one fun _ _ ↦ (tsum_fintype _).symm.trans PX.tsum_coe)) := rfl
@[simp] lemma iidFeaturePMF_apply [Fintype X] (N : ℕ) (PX : PMF X) (x : Fin N → X) :
    iidFeaturePMF N PX x = ∏ i : Fin N, PX (x i) := rfl

/-- Discrete memoryless channel sequence law $P_\phi(y^N \mid x^N)$ (`main.tex:821`). -/
@[expose] def channelSeqPMF [Fintype Y] (N : ℕ) (P_φ : X → PMF Y) (x : Fin N → X) :
    PMF (Fin N → Y) :=
  PMF.ofFintype (fun y : Fin N → Y ↦ ∏ i : Fin N, P_φ (x i) (y i))
    ((Fintype.prod_sum fun i b ↦ P_φ (x i) b).symm.trans
      (Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (P_φ (x i)).tsum_coe))
lemma channelSeqPMF_def [Fintype Y] (N : ℕ) (P_φ : X → PMF Y) (x : Fin N → X) :
    channelSeqPMF N P_φ x = PMF.ofFintype (fun y : Fin N → Y ↦ ∏ i : Fin N, P_φ (x i) (y i))
      ((Fintype.prod_sum fun i b ↦ P_φ (x i) b).symm.trans
        (Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (P_φ (x i)).tsum_coe)) := rfl
@[simp] lemma channelSeqPMF_apply [Fintype Y] (N : ℕ) (P_φ : X → PMF Y) (x : Fin N → X)
    (y : Fin N → Y) : channelSeqPMF N P_φ x y = ∏ i : Fin N, P_φ (x i) (y i) := rfl

/-- Joint $(X^N, Y^N)$ distribution $P(x^N) P_\phi(y^N \mid x^N)$ (`arXiv:2405.07252v1`, V-B). -/
@[expose] def supJointModel [Fintype X] [Fintype Y] (N : ℕ) (PX : PMF X) (P_φ : X → PMF Y) :
    PMF ((Fin N → X) × (Fin N → Y)) :=
  (iidFeaturePMF N PX).bind fun x ↦ (channelSeqPMF N P_φ x).map fun y ↦ (x, y)
lemma supJointModel_def [Fintype X] [Fintype Y] (N : ℕ) (PX : PMF X) (P_φ : X → PMF Y) :
    supJointModel N PX P_φ =
      (iidFeaturePMF N PX).bind fun x ↦ (channelSeqPMF N P_φ x).map fun y ↦ (x, y) := rfl
@[simp] lemma supJointModel_apply [Fintype X] [Fintype Y] (N : ℕ) (PX : PMF X)
    (P_φ : X → PMF Y) (q : (Fin N → X) × (Fin N → Y)) : supJointModel N PX P_φ q =
      (∏ i : Fin N, PX (q.1 i)) * ∏ i : Fin N, P_φ (q.1 i) (q.2 i) :=
  pmf_bind_map_eq_single (iidFeaturePMF N PX) (channelSeqPMF N P_φ) Prod.mk
    (fun _ _ h ↦ Prod.ext_iff.mp h) (Prod.eta q)

/-- Single-step conditional KL divergence $D_c(P_\phi \| P_\theta)$ (`main.tex:840`). -/
@[expose] def supCondKLDivChannel (PX : PMF X) (P_φ P_θ : X → PMF Y) : ℝ≥0∞ :=
  @klDiv (X × Y) ⊤ (@PMF.toMeasure (X × Y) ⊤ (PX.bind fun x ↦ (P_φ x).map (x, ·)))
    (@PMF.toMeasure (X × Y) ⊤ (PX.bind fun x ↦ (P_θ x).map (x, ·)))
lemma supCondKLDivChannel_def (PX : PMF X) (P_φ P_θ : X → PMF Y) :
    supCondKLDivChannel PX P_φ P_θ =
      @klDiv (X × Y) ⊤ (@PMF.toMeasure (X × Y) ⊤ (PX.bind fun x ↦ (P_φ x).map (x, ·)))
        (@PMF.toMeasure (X × Y) ⊤ (PX.bind fun x ↦ (P_θ x).map (x, ·))) := rfl
@[simp] lemma supCondKLDivChannel_self (PX : PMF X) (P : X → PMF Y) :
    supCondKLDivChannel PX P P = 0 := @klDiv_self (X × Y) ⊤ _ _

/-- Set conditional KL divergence $D_c(P_\phi \| \Theta)$ (`main.tex:846`). -/
@[expose] def supCondSetDiv (PX : PMF X) (P_φ : X → PMF Y) (Θ : Set (X → PMF Y)) : ℝ≥0∞ :=
  ⨅ P_θ ∈ Θ, supCondKLDivChannel PX P_φ P_θ
lemma supCondSetDiv_def (PX : PMF X) (P_φ : X → PMF Y) (Θ : Set (X → PMF Y)) :
    supCondSetDiv PX P_φ Θ = ⨅ P_θ ∈ Θ, supCondKLDivChannel PX P_φ P_θ := rfl
lemma supCondSetDiv_eq_zero_of_mem (PX : PMF X) {P : X → PMF Y} {Θ : Set (X → PMF Y)}
    (hP : P ∈ Θ) : supCondSetDiv PX P Θ = 0 :=
  le_zero_iff.mp ((iInf₂_le P hP).trans_eq (supCondKLDivChannel_self PX P))
lemma supCondSetDiv_le_of_mem (PX : PMF X) (P_φ : X → PMF Y) {P_θ : X → PMF Y}
    {Θ : Set (X → PMF Y)} (hθ : P_θ ∈ Θ) :
    supCondSetDiv PX P_φ Θ ≤ supCondKLDivChannel PX P_φ P_θ := iInf₂_le P_θ hθ

/-- Joint $(X^N, Y^N)$ model pairing `PX` and the $(N - 1)$-prefix of `P_φ` with predictor
$Q(y_N \mid x^N, y^{N-1})$ (`arXiv:2405.07252v1`, eq. 50). -/
@[expose] def supPrefixBindKernel [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    PMF ((Fin N → X) × (Fin N → Y)) :=
  (iidFeaturePMF N PX).bind fun x ↦ (channelSeqPMF (N - 1) P_φ (batchPrefix hN x)).bind fun u ↦
    (Q (x, u)).map fun z ↦ (x, snocSeq hN u z)
lemma supPrefixBindKernel_def [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    supPrefixBindKernel hN PX P_φ Q = (iidFeaturePMF N PX).bind fun x ↦
      (channelSeqPMF (N - 1) P_φ (batchPrefix hN x)).bind fun u ↦
        (Q (x, u)).map fun z ↦ (x, snocSeq hN u z) := rfl
@[simp] lemma supPrefixBindKernel_apply [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y)
    (q : (Fin N → X) × (Fin N → Y)) :
    supPrefixBindKernel hN PX P_φ Q q = (∏ i : Fin N, PX (q.1 i)) *
      (∏ i : Fin (N - 1), P_φ (q.1 ⟨i.1, by omega⟩) (q.2 ⟨i.1, by omega⟩)) *
      Q (q.1, batchPrefix hN q.2) (testOutcome hN q.2) := by
  classical
  rcases q with ⟨x, y⟩; dsimp only; rw [supPrefixBindKernel_def, PMF.bind_apply]
  refine (tsum_eq_single x fun x' hx' ↦ mul_eq_zero_of_right _ (PMF.bind_apply _ _ _ ▸
    tsum_eq_zero_iff.mpr fun u ↦ mul_eq_zero_of_right _ (PMF.map_apply _ _ _ ▸
      tsum_eq_zero_iff.mpr fun z ↦
        ite_eq_right fun h ↦ False.elim (hx' (congrArg Prod.fst h).symm)))).trans ?_
  rw [iidFeaturePMF_apply, mul_assoc]
  exact congrArg ((∏ i : Fin N, PX (x i)) * ·) (pmf_bind_map_eq_single (a := batchPrefix hN y)
    (channelSeqPMF (N - 1) P_φ (batchPrefix hN x)) (fun u ↦ Q (x, u))
    (fun u z ↦ (x, snocSeq hN u z))
    (fun u z h ↦ have h' := congrArg Prod.snd h;
      ⟨by simpa using congrArg (batchPrefix hN) h', by simpa using congrArg (testOutcome hN) h'⟩)
    (Prod.ext rfl (snocSeq_batchPrefix_testOutcome hN y)))

/-- Predictive conditional KL divergence $D(P_\phi(Y_N \mid X^N, Y^{N-1}) \| Q)$ (`eq. 50`). -/
@[expose] def supCondKLDivPred [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    ℝ≥0∞ :=
  @klDiv ((Fin N → X) × (Fin N → Y)) ⊤
    (@PMF.toMeasure ((Fin N → X) × (Fin N → Y)) ⊤ (supJointModel N PX P_φ))
    (@PMF.toMeasure ((Fin N → X) × (Fin N → Y)) ⊤ (supPrefixBindKernel hN PX P_φ Q))
lemma supCondKLDivPred_def [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    supCondKLDivPred hN PX P_φ Q = @klDiv ((Fin N → X) × (Fin N → Y)) ⊤
      (@PMF.toMeasure ((Fin N → X) × (Fin N → Y)) ⊤ (supJointModel N PX P_φ))
      (@PMF.toMeasure ((Fin N → X) × (Fin N → Y)) ⊤ (supPrefixBindKernel hN PX P_φ Q)) := rfl

/-- Supervised batch log-loss regret $R_N(P_\phi, P_\theta, Q)$ (`main.tex:832-835`). -/
@[expose] def supRegret [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N) (PX : PMF X)
    (P_φ P_θ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) : EReal :=
  (supCondKLDivPred hN PX P_φ Q : EReal) - (supCondKLDivChannel PX P_φ P_θ : EReal)
lemma supRegret_def [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N) (PX : PMF X)
    (P_φ P_θ : X → PMF Y) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    supRegret hN PX P_φ P_θ Q =
      (supCondKLDivPred hN PX P_φ Q : EReal) - (supCondKLDivChannel PX P_φ P_θ : EReal) := rfl

/-- Supervised min-max regret $R^*_N(\Theta, \Phi)$ (`eq. 49`, `main.tex:826`). -/
@[expose] def minimaxSupRegret [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (Θ Φ : Set (X → PMF Y)) : EReal :=
  ⨅ Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y,
    ⨆ P_θ ∈ Θ, ⨆ P_φ ∈ Φ, supRegret hN PX P_φ P_θ Q
lemma minimaxSupRegret_def [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (Θ Φ : Set (X → PMF Y)) :
    minimaxSupRegret hN PX Θ Φ = ⨅ Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y,
      ⨆ P_θ ∈ Θ, ⨆ P_φ ∈ Φ, supRegret hN PX P_φ P_θ Q := rfl

/-- Mixture conditional channel probability $\sum_\phi \pi(\phi) P_\phi(y^N \mid x^N)$
(`arXiv:2405.07252v1`, eq. 53, `main.tex:862`). -/
@[expose] def supMixtureChannelProb {N : ℕ} (p : PMF (X → PMF Y))
    (x : Fin N → X) (y : Fin N → Y) : ℝ≥0∞ :=
  ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin N, P_φ (x i) (y i)
lemma supMixtureChannelProb_def {N : ℕ} (p : PMF (X → PMF Y))
    (x : Fin N → X) (y : Fin N → Y) : supMixtureChannelProb p x y =
      ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin N, P_φ (x i) (y i) := rfl

private lemma sum_supMixtureChannelProb_snocSeq [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (X → PMF Y)) (x : Fin N → X) (u : Fin (N - 1) → Y) :
    ∑ z : Y, supMixtureChannelProb p x (snocSeq hN u z) =
      ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i) := by
  simp only [supMixtureChannelProb_def]
  rw [← tsum_fintype (L := .unconditional _) (fun z : Y ↦ ∑' P_φ : X → PMF Y,
    p P_φ * ∏ i : Fin N, P_φ (x i) (snocSeq hN u z i)), tsum_comm]
  refine tsum_congr fun P_φ ↦ ?_
  simp_rw [prod_fin_snocSeq hN x P_φ u, ← mul_assoc, tsum_fintype, ← Finset.mul_sum,
    (tsum_fintype _).symm.trans (P_φ (testOutcome hN x)).tsum_coe, mul_one]

private lemma supMixturePrefixProb_ne_top {N : ℕ} (hN : 1 ≤ N) (p : PMF (X → PMF Y))
    (x : Fin N → X) (u : Fin (N - 1) → Y) :
    (∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i)) ≠ ∞ :=
  (lt_of_le_of_lt ((tsum_le_tsum fun _ ↦ mul_le_of_le_one_right'
    (Finset.prod_le_one fun _ _ ↦ PMF.coe_le_one _ _)).trans_eq p.tsum_coe)
    ENNReal.one_lt_top).ne

/-- Bayesian mixture universal supervised predictor $Q_\pi(y_N \mid x^N, y^{N-1})$
(`arXiv:2405.07252v1`, Theorem 6, eq. 53, `main.tex:862`). -/
def supMixturePredictor [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (X → PMF Y)) (w : (Fin N → X) × (Fin (N - 1) → Y)) : PMF Y :=
  if hden : (∑' P_φ : X → PMF Y,
      p P_φ * ∏ i : Fin (N - 1), P_φ (w.1 ⟨i.1, by omega⟩) (w.2 i)) = 0 then
    PMF.uniformFintype Y
  else
    PMF.ofFintype (fun z : Y ↦ supMixtureChannelProb p w.1 (snocSeq hN w.2 z) /
      ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin (N - 1), P_φ (w.1 ⟨i.1, by omega⟩) (w.2 i))
      (by rw [← ENNReal.sum_div, sum_supMixtureChannelProb_snocSeq hN p w.1 w.2,
        ENNReal.div_self hden (supMixturePrefixProb_ne_top hN p w.1 w.2)])
@[simp] lemma supMixturePredictor_apply [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (X → PMF Y)) (w : (Fin N → X) × (Fin (N - 1) → Y)) (z : Y) :
    supMixturePredictor hN p w z =
      if (∑' P_φ : X → PMF Y,
          p P_φ * ∏ i : Fin (N - 1), P_φ (w.1 ⟨i.1, by omega⟩) (w.2 i)) = 0 then
        PMF.uniformFintype Y z
      else supMixtureChannelProb p w.1 (snocSeq hN w.2 z) / ∑' P_φ : X → PMF Y,
          p P_φ * ∏ i : Fin (N - 1), P_φ (w.1 ⟨i.1, by omega⟩) (w.2 i) := by
  by_cases hden : (∑' P_φ : X → PMF Y,
      p P_φ * ∏ i : Fin (N - 1), P_φ (w.1 ⟨i.1, by omega⟩) (w.2 i)) = 0 <;>
    simp [supMixturePredictor, hden]
lemma supMixturePredictor_apply_of_ne_zero [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (X → PMF Y)) {x : Fin N → X} {u : Fin (N - 1) → Y}
    (hden : (∑' P_φ : X → PMF Y,
      p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i)) ≠ 0) (z : Y) :
    supMixturePredictor hN p (x, u) z = supMixtureChannelProb p x (snocSeq hN u z) /
      ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i) := by
  simp [hden]

/-- Joint distribution $P(\phi, x^N, y^N)$ induced by prior `p` (`main.tex:921`). -/
@[expose] def supPriorJointPMF [Fintype X] [Fintype Y] (N : ℕ) (PX : PMF X)
    (p : PMF (X → PMF Y)) : PMF ((X → PMF Y) × ((Fin N → X) × (Fin N → Y))) :=
  p.bind fun P_φ ↦ (supJointModel N PX P_φ).map fun xy ↦ (P_φ, xy)
lemma supPriorJointPMF_def [Fintype X] [Fintype Y] (N : ℕ) (PX : PMF X)
    (p : PMF (X → PMF Y)) : supPriorJointPMF N PX p =
      p.bind fun P_φ ↦ (supJointModel N PX P_φ).map fun xy ↦ (P_φ, xy) := rfl
@[simp] lemma supPriorJointPMF_apply [Fintype X] [Fintype Y] (N : ℕ) (PX : PMF X)
    (p : PMF (X → PMF Y)) (q : (X → PMF Y) × ((Fin N → X) × (Fin N → Y))) :
    supPriorJointPMF N PX p q =
      p q.1 * ((∏ i : Fin N, PX (q.2.1 i)) * ∏ i : Fin N, q.1 (q.2.1 i) (q.2.2 i)) := by
  rw [supPriorJointPMF_def, pmf_bind_map_eq_single p (supJointModel N PX) Prod.mk
    (fun _ _ h ↦ Prod.ext_iff.mp h) (Prod.eta q), supJointModel_apply]

/-- Conditional mutual information $I_\pi(Y_N; \Phi \mid X^N, Y^{N-1})$ (`eqs. 53 & 60`). -/
def supPriorCondMutualInfo [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (p : PMF (X → PMF Y)) : ℝ≥0∞ := by
  classical
  by_cases hfin : p.support.Finite
  · have _ : Nonempty hfin.toFinset :=
      ⟨⟨p.support_nonempty.choose, hfin.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
    let _ : MeasurableSpace hfin.toFinset := ⊤; let _ : MeasurableSpace (Fin N → X) := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin (N - 1) → Y) := ⊤
    let _ : MeasurableSpace Y := ⊤
    exact condMutualInfoRV
      (fun ω : hfin.toFinset × ((Fin N → X) × (Fin N → Y)) ↦ testOutcome hN ω.2.2) Prod.fst
      (fun ω : hfin.toFinset × ((Fin N → X) × (Fin N → Y)) ↦ (ω.2.1, batchPrefix hN ω.2.2))
      ((priorSupportPMF p hfin).bind fun s ↦
        (supJointModel N PX s.1).map fun xy ↦ (s, xy)).toMeasure
  · exact 0
/-- Public representation of `supPriorCondMutualInfo` for a finitely supported prior `p`. -/
lemma supPriorCondMutualInfo_of_finite [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (p : PMF (X → PMF Y)) (hp : p.support.Finite) :
    let _ : MeasurableSpace hp.toFinset := ⊤; let _ : MeasurableSpace (Fin N → X) := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin (N - 1) → Y) := ⊤
    let _ : MeasurableSpace Y := ⊤
    have _ : Nonempty hp.toFinset :=
      ⟨⟨p.support_nonempty.choose, hp.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
    supPriorCondMutualInfo hN PX p = condMutualInfoRV
      (fun ω : hp.toFinset × ((Fin N → X) × (Fin N → Y)) ↦ testOutcome hN ω.2.2) Prod.fst
      (fun ω : hp.toFinset × ((Fin N → X) × (Fin N → Y)) ↦ (ω.2.1, batchPrefix hN ω.2.2))
      ((priorSupportPMF p hp).bind fun s ↦
        (supJointModel N PX s.1).map fun xy ↦ (s, xy)).toMeasure := by
  classical
  dsimp only
  rw [supPriorCondMutualInfo, dite_eq_left hp]

/-- Supervised regret objective $J(\pi)$ (`Theorem 6`, `eq. 52`, `main.tex:856`). -/
@[expose] def supRegretObjective [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (Θ : Set (X → PMF Y)) (p : PMF (X → PMF Y)) :
    EReal :=
  (supPriorCondMutualInfo hN PX p : EReal) -
    (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal)
lemma supRegretObjective_def [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (Θ : Set (X → PMF Y)) (p : PMF (X → PMF Y)) :
    supRegretObjective hN PX Θ p = (supPriorCondMutualInfo hN PX p : EReal) -
      (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal) := rfl

end SupervisedDefs

section MixtureOptimality
variable {X Y : Type*}

private lemma supJointModel_eq_prefix_mul [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (x : Fin N → X) (y : Fin N → Y) :
    supJointModel N PX P_φ (x, y) = iidFeaturePMF N PX x *
      (∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (y ⟨i.1, by omega⟩)) *
      P_φ (testOutcome hN x) (testOutcome hN y) := by
  rw [supJointModel_apply, iidFeaturePMF_apply,
    prod_fin_eq_prefix_mul_last hN (fun i ↦ P_φ (x i) (y i)), mul_assoc]; rfl

private lemma tsum_pmf_mul_eq_sum {α : Type*} (p : PMF α) (hp : p.support.Finite)
    (f : α → ℝ≥0∞) : (∑' a, p a * f a) = ∑ a ∈ hp.toFinset, p a * f a :=
  tsum_eq_sum fun a ha ↦ by
    have hp0 : p a = 0 := by
      by_contra h; exact ha (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr h))
    simp [hp0]

private lemma supMixturePredictor_ne_zero_of_support [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) {p : PMF (X → PMF Y)} (hp : p.support.Finite)
    {P_φ : X → PMF Y} (hP : p P_φ ≠ 0) {xy : (Fin N → X) × (Fin N → Y)}
    (hxy : supJointModel N PX P_φ xy ≠ 0) :
    supMixturePredictor hN p (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0 := by
  have hmem := hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hP)
  have hxy' := (supJointModel_eq_prefix_mul hN PX P_φ xy.1 xy.2) ▸ hxy
  have hpre := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy').1).2
  have hfull : (∏ i : Fin N, P_φ (xy.1 i) (xy.2 i)) ≠ 0 :=
    (prod_fin_eq_prefix_mul_last hN (fun i ↦ P_φ (xy.1 i) (xy.2 i))).symm ▸
      mul_ne_zero hpre (mul_ne_zero_iff.mp hxy').2
  have hden : (∑' P, p P * ∏ i : Fin (N - 1), P (xy.1 ⟨i.1, by omega⟩) (batchPrefix hN xy.2 i)) ≠
      0 := by
    rw [tsum_pmf_mul_eq_sum p hp]; intro hs
    exact mul_ne_zero hP hpre (Finset.sum_eq_zero_iff.mp hs P_φ hmem)
  have hnum : supMixtureChannelProb p xy.1
      (snocSeq hN (batchPrefix hN xy.2) (testOutcome hN xy.2)) ≠ 0 := by
    rw [snocSeq_batchPrefix_testOutcome, supMixtureChannelProb_def, tsum_pmf_mul_eq_sum p hp]
    intro hs; exact mul_ne_zero hP hfull (Finset.sum_eq_zero_iff.mp hs P_φ hmem)
  rw [supMixturePredictor_apply_of_ne_zero hN p hden]
  exact ENNReal.div_ne_zero.mpr ⟨hnum, supMixturePrefixProb_ne_top hN p _ _⟩

private lemma klDiv_eq_ofReal_sum_of_ac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (π R : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure R] (hsupp : ∀ a : α, R {a} = 0 → π {a} = 0) :
    klDiv π R = ENNReal.ofReal (∑ a : α, (π {a}).toReal *
        Real.log ((π {a}).toReal / (R {a}).toReal)) ∧
      0 ≤ ∑ a : α, (π {a}).toReal * Real.log ((π {a}).toReal / (R {a}).toReal) := by
  have hac : π ≪ R := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun a ha ↦ hsupp a (measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ha)) hs)
  have hsum : ∀ (μ : Measure α) [IsProbabilityMeasure μ], ∑ a : α, (μ {a}).toReal = 1 :=
    fun μ _ ↦ by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      show ∑ a : α, μ {a} = μ Set.univ by rw [sum_measure_singleton, Finset.coe_univ],
      measure_univ, ENNReal.toReal_one]
  refine ⟨?_, ?_⟩
  · rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hRa : R {a} = 0
    · simp [hsupp a hRa]
    · simp only [smul_eq_mul]
      rw [Measure.llr_eq_log_real_div_real_singleton π R a hRa (measure_ne_top R _)]; rfl
  · rw [← discreteKLDiv_eq_sum]
    exact discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (hsum π) (hsum R) fun a ha ↦ by
      have hRa : R {a} = 0 := by
        by_contra h; exact ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top _ _⟩ ha
      simp [hsupp a hRa]

private lemma supCondKLDivPred_eq_top_of_not_ac [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    {PX : PMF X} {P_φ : X → PMF Y} {Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y}
    {xy : (Fin N → X) × (Fin N → Y)} (hP : supJointModel N PX P_φ xy ≠ 0)
    (hQ : Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) = 0) :
    supCondKLDivPred hN PX P_φ Q = ∞ := by
  let m : MeasurableSpace ((Fin N → X) × (Fin N → Y)) := ⊤
  rw [supCondKLDivPred_def]; refine @klDiv_of_not_ac _ m _ _ fun hac ↦ ?_
  have hP0 := hac (by
    rw [@PMF.toMeasure_apply_singleton _ m _ xy trivial, supPrefixBindKernel_apply, hQ, mul_zero])
  rw [@PMF.toMeasure_apply_singleton _ m _ xy trivial] at hP0; exact hP hP0

private lemma supCondKLDivPred_eq_ofReal_sum [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    {PX : PMF X} {P_φ : X → PMF Y} {Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y}
    (hsupp : ∀ xy : (Fin N → X) × (Fin N → Y), supJointModel N PX P_φ xy ≠ 0 →
      Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0) :
    supCondKLDivPred hN PX P_φ Q = ENNReal.ofReal (∑ xy : (Fin N → X) × (Fin N → Y),
      (supJointModel N PX P_φ xy).toReal * Real.log ((P_φ (testOutcome hN xy.1)
        (testOutcome hN xy.2)).toReal / (Q (xy.1, batchPrefix hN xy.2)
          (testOutcome hN xy.2)).toReal)) ∧
      0 ≤ ∑ xy : (Fin N → X) × (Fin N → Y), (supJointModel N PX P_φ xy).toReal *
        Real.log ((P_φ (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
          (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal) := by
  let _ : MeasurableSpace ((Fin N → X) × (Fin N → Y)) := ⊤
  have _ : MeasurableSingletonClass ((Fin N → X) × (Fin N → Y)) := ⟨fun _ ↦ trivial⟩
  have hres := klDiv_eq_ofReal_sum_of_ac (supJointModel N PX P_φ).toMeasure
    (supPrefixBindKernel hN PX P_φ Q).toMeasure fun xy hR0 ↦ by
    rw [PMF.toMeasure_apply_singleton _ xy trivial, supPrefixBindKernel_apply, mul_eq_zero] at hR0
    rw [PMF.toMeasure_apply_singleton _ xy trivial]
    rcases hR0 with hpre | hQ
    · rw [supJointModel_eq_prefix_mul hN PX P_φ xy.1 xy.2, iidFeaturePMF_apply, hpre, zero_mul]
    · by_contra h; exact hsupp xy h hQ
  rw [show (∑ xy : (Fin N → X) × (Fin N → Y),
        ((supJointModel N PX P_φ).toMeasure {xy}).toReal *
          Real.log (((supJointModel N PX P_φ).toMeasure {xy}).toReal /
            ((supPrefixBindKernel hN PX P_φ Q).toMeasure {xy}).toReal)) =
      ∑ xy : (Fin N → X) × (Fin N → Y), (supJointModel N PX P_φ xy).toReal *
        Real.log ((P_φ (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
          (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal) from
    Finset.sum_congr rfl fun xy _ ↦ by
      simp only [PMF.toMeasure_apply_singleton _ xy trivial]
      by_cases hPxy : supJointModel N PX P_φ xy = 0; · simp [hPxy]
      have hsp := supJointModel_eq_prefix_mul hN PX P_φ xy.1 xy.2; rw [iidFeaturePMF_apply] at hsp
      have hpre_ne : (∏ i : Fin N, PX (xy.1 i)).toReal *
          (∏ i : Fin (N - 1), P_φ (xy.1 ⟨i.1, by omega⟩) (xy.2 ⟨i.1, by omega⟩)).toReal ≠ 0 :=
        mul_ne_zero (ENNReal.toReal_pos (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (hsp ▸ hPxy)).1).1 (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _)).ne'
          (ENNReal.toReal_pos (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hsp ▸ hPxy)).1).2
            (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _)).ne'
      rw [hsp, supPrefixBindKernel_apply]; simp only [ENNReal.toReal_mul]
      rw [mul_div_mul_left _ _ hpre_ne]] at hres
  exact hres

private lemma measure_fst_singleton {α β : Type*} [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure (α × β)) (a : α) : μ.fst {a} = ∑ b : β, μ {(a, b)} := by
  rw [Measure.fst_apply (measurableSet_singleton a),
    show Prod.fst ⁻¹' ({a} : Set α) = ⋃ b : β, {(a, b)} by ext ⟨_, _⟩; simp [eq_comm],
    measure_iUnion (fun _ _ hb ↦ Set.disjoint_singleton.mpr fun h ↦
      hb (congrArg Prod.snd h)) (fun _ ↦ measurableSet_singleton _), tsum_fintype]

private lemma measure_snd_singleton {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure (α × β)) (b : β) : μ.snd {b} = ∑ a : α, μ {(a, b)} := by
  rw [Measure.snd_apply (measurableSet_singleton b),
    show Prod.snd ⁻¹' ({b} : Set β) = ⋃ a : α, {(a, b)} by ext ⟨_, _⟩; simp [eq_comm],
    measure_iUnion (fun _ _ ha ↦ Set.disjoint_singleton.mpr fun h ↦
      ha (congrArg Prod.fst h)) (fun _ ↦ measurableSet_singleton _), tsum_fintype]

private lemma priorExpectation_supMix_ne_top [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) {p : PMF (X → PMF Y)} (hp : p.support.Finite) :
    priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ (supMixturePredictor hN p)) ≠ ∞ :=
  priorExpectation_ne_top_of_forall hp fun _ hP ↦
    (supCondKLDivPred_eq_ofReal_sum hN fun _ hxy ↦ supMixturePredictor_ne_zero_of_support hN PX hp
      ((PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp hP)) hxy).1 ▸ ENNReal.ofReal_ne_top

private lemma supJointModel_snocSeq_eq_zero_of_prefix_zero [Fintype X] [Fintype Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) {p : PMF (X → PMF Y)} (hp : p.support.Finite)
    {x : Fin N → X} {u : Fin (N - 1) → Y}
    (hpre : iidFeaturePMF N PX x * (∑' P_φ : X → PMF Y,
      p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i)) = 0)
    (z : Y) {P : X → PMF Y} (hP : P ∈ hp.toFinset) :
    p P * supJointModel N PX P (x, snocSeq hN u z) = 0 := by
  by_contra hne
  rw [supJointModel_eq_prefix_mul hN PX P x (snocSeq hN u z),
    prod_prefix_snocSeq hN x (fun a b ↦ P a b) u z] at hne
  have hm := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2).1
  have hden : (∑' P_φ : X → PMF Y,
      p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i)) ≠ 0 := by
    rw [tsum_pmf_mul_eq_sum p hp]; intro hs
    exact mul_ne_zero (mul_ne_zero_iff.mp hne).1 hm.2 (Finset.sum_eq_zero_iff.mp hs P hP)
  exact mul_ne_zero hm.1 hden hpre

/-- **Pythagorean / golden-formula identity for supervised conditional mutual information**:
$I_\pi(Y_N; \Phi \mid X^N, Y^{N-1}) = E_\pi[D(P_\phi \Vert Q_\pi)]$ (`arXiv:2405.07252v1`,
eqs. 58--60, `main.tex:918-939`). -/
theorem supPriorCondMutualInfo_eq_priorExpectation_supCondKLDivPred
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (p : PMF (X → PMF Y)) (hp : p.support.Finite) :
    supPriorCondMutualInfo hN PX p =
      priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ (supMixturePredictor hN p)) := by
  classical
  let _ : MeasurableSpace hp.toFinset := ⊤; let _ : MeasurableSpace (Fin N → X) := ⊤
  let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin (N - 1) → Y) := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : DiscreteMeasurableSpace hp.toFinset := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin N → X) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin N → Y) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin (N - 1) → Y) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty hp.toFinset :=
    ⟨⟨p.support_nonempty.choose, hp.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
  let ρ : Measure (((Fin N → X) × (Fin (N - 1) → Y)) × (Y × hp.toFinset)) :=
    ((priorSupportPMF p hp).bind fun s ↦ (supJointModel N PX s.1).map fun xy ↦ (s, xy))
      |>.toMeasure.map fun ω ↦ ((ω.2.1, batchPrefix hN ω.2.2), (testOutcome hN ω.2.2, ω.1))
  have _ : IsProbabilityMeasure ρ := ⟨by
    change (((priorSupportPMF p hp).bind _).toMeasure.map _) Set.univ = 1
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ]; simp⟩
  have hsing : ∀ x u z (s : hp.toFinset), ρ {((x, u), (z, s))} =
      p s.1 * (iidFeaturePMF N PX x * ∏ i : Fin N, s.1 (x i) (snocSeq hN u z i)) := fun x u z s ↦ by
    have hpre : (fun ω : hp.toFinset × ((Fin N → X) × (Fin N → Y)) ↦
        ((ω.2.1, batchPrefix hN ω.2.2), (testOutcome hN ω.2.2, ω.1))) ⁻¹' {((x, u), (z, s))} =
        {(s, (x, snocSeq hN u z))} := by
      ext ⟨s', x', y'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun ⟨⟨hx, hu⟩, hz, hs⟩ ↦ ⟨hs, hx, ?_⟩, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
      rw [← snocSeq_batchPrefix_testOutcome hN y', hu, hz]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      pmf_bind_map_eq_single (priorSupportPMF p hp) (fun s ↦ supJointModel N PX s.1) Prod.mk
        (fun _ _ h ↦ Prod.ext_iff.mp h) rfl, priorSupportPMF_apply, supJointModel_apply,
      iidFeaturePMF_apply]
  have hfst : ∀ x u, ρ.fst {(x, u)} = iidFeaturePMF N PX x *
      ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i) := fun x u ↦ by
    rw [measure_fst_singleton, Fintype.sum_prod_type]; simp_rw [hsing]
    rw [Finset.sum_comm, tsum_pmf_mul_eq_sum p hp, Finset.mul_sum,
      ← Finset.sum_coe_sort hp.toFinset]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have ht : ∀ z : Y, p s.1 * (iidFeaturePMF N PX x * ∏ i : Fin N, s.1 (x i) (snocSeq hN u z i)) =
        (iidFeaturePMF N PX x * (p s.1 * ∏ i : Fin (N - 1), s.1 (x ⟨i.1, by omega⟩) (u i))) *
          s.1 (testOutcome hN x) z := fun z ↦ by rw [prod_fin_snocSeq hN x s.1 u z]; ring
    simp_rw [ht, ← Finset.mul_sum, (tsum_fintype _).symm.trans (s.1 (testOutcome hN x)).tsum_coe,
      mul_one]
  have hck : ∀ {x u}, ρ.fst {(x, u)} ≠ 0 → ∀ z (s : hp.toFinset),
      ρ.condKernel (x, u) {(z, s)} = (ρ.fst {(x, u)})⁻¹ *
        (p s.1 * (iidFeaturePMF N PX x * ∏ i : Fin N, s.1 (x i) (snocSeq hN u z i))) :=
    fun hw z s ↦ by rw [Measure.condKernel_apply_of_ne_zero hw, Set.singleton_prod_singleton, hsing]
  have hck_fst : ∀ {x u}, ρ.fst {(x, u)} ≠ 0 →
      (ρ.condKernel (x, u)).fst = (supMixturePredictor hN p (x, u)).toMeasure := fun {x u} hw ↦ by
    have hx_ne := (mul_ne_zero_iff.mp (hfst x u ▸ hw)).1
    have hx_top := PMF.apply_ne_top (iidFeaturePMF N PX) x
    have hden_ne := (mul_ne_zero_iff.mp (hfst x u ▸ hw)).2
    ext E _; rw [← Set.Finite.coe_toFinset (Set.toFinite E), ← sum_measure_singleton,
      ← sum_measure_singleton]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [measure_fst_singleton]; simp_rw [hck hw z, ← Finset.mul_sum,
      mul_left_comm (p _) (iidFeaturePMF N PX x), ← Finset.mul_sum,
      Finset.sum_coe_sort hp.toFinset (fun P ↦ p P * ∏ i : Fin N, P (x i) (snocSeq hN u z i)),
      ← tsum_pmf_mul_eq_sum p hp, ← supMixtureChannelProb_def]
    rw [hfst x u, ENNReal.mul_inv (Or.inl hx_ne) (Or.inl hx_top),
      PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z),
      supMixturePredictor_apply_of_ne_zero hN p hden_ne z, div_eq_mul_inv, mul_assoc,
      mul_left_comm _ (iidFeaturePMF N PX x), ← mul_assoc (iidFeaturePMF N PX x)⁻¹,
      ENNReal.inv_mul_cancel hx_ne hx_top, one_mul, mul_comm]
  have hck_snd : ∀ {x u} (s : hp.toFinset), ρ.fst {(x, u)} ≠ 0 →
      (ρ.condKernel (x, u)).snd {s} = (ρ.fst {(x, u)})⁻¹ *
        (p s.1 * (iidFeaturePMF N PX x * ∏ i : Fin (N - 1), s.1 (x ⟨i.1, by omega⟩) (u i))) :=
    fun {x u} s hw ↦ by
    rw [measure_snd_singleton]; simp_rw [hck hw, ← Finset.mul_sum]; congr 2
    simp_rw [prod_fin_snocSeq hN x s.1 u, ← Finset.mul_sum]
    rw [(tsum_fintype _).symm.trans (s.1 (testOutcome hN x)).tsum_coe, mul_one]
  let F : ((Fin N → X) × (Fin (N - 1) → Y)) → ℝ := fun w ↦ ∑ z : Y, ∑ s : hp.toFinset,
    (p s.1).toReal * ((supJointModel N PX s.1 (w.1, snocSeq hN w.2 z)).toReal *
      Real.log ((s.1 (testOutcome hN w.1) z).toReal / (supMixturePredictor hN p w z).toReal))
  have hF_eq : ∀ {w} (hfw : ρ.fst {w} ≠ 0), klDiv (ρ.condKernel w)
      ((ρ.condKernel w).fst.prod (ρ.condKernel w).snd) * ρ.fst {w} = ENNReal.ofReal (F w) ∧
      0 ≤ F w := fun {w} hfw ↦ by
    rcases w with ⟨x, u⟩
    have _ : IsProbabilityMeasure (ρ.condKernel (x, u)) := IsMarkovKernel.isProbabilityMeasure _
    have hres := klDiv_eq_ofReal_sum_of_ac (ρ.condKernel (x, u))
      ((ρ.condKernel (x, u)).fst.prod (ρ.condKernel (x, u)).snd) fun ⟨z, s⟩ h0 ↦ by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, hck_fst hfw,
          PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), hck_snd s hfw,
          mul_eq_zero] at h0
        rw [hck hfw z s]; rcases h0 with hQ0 | hmul0
        · by_contra hne
          have hm := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).2
          have hjoint : supJointModel N PX s.1 (x, snocSeq hN u z) ≠ 0 := by
            simpa [supJointModel_apply, iidFeaturePMF_apply] using hm.2
          have hQne := supMixturePredictor_ne_zero_of_support hN PX hp hm.1 hjoint
          dsimp only at hQne; rw [batchPrefix_snocSeq, testOutcome_snocSeq] at hQne
          exact hQne hQ0
        · rcases mul_eq_zero.mp hmul0 with hinv | hmul
          · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
          · rcases mul_eq_zero.mp hmul with hp0' | hpre0; · simp [hp0']
            rcases mul_eq_zero.mp hpre0 with hx0 | hc0; · simp [hx0]
            simp [prod_fin_snocSeq hN x s.1 u, hc0]
    have hprod_eq : (∑ q : Y × hp.toFinset, (ρ.condKernel (x, u) {q}).toReal *
          Real.log ((ρ.condKernel (x, u) {q}).toReal /
            (((ρ.condKernel (x, u)).fst.prod (ρ.condKernel (x, u)).snd) {q}).toReal)) *
        (ρ.fst {(x, u)}).toReal = F (x, u) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hps : p s.1 = 0; · simp [hck hfw z s, hps]
      by_cases hxy : supJointModel N PX s.1 (x, snocSeq hN u z) = 0
      · have h0 : iidFeaturePMF N PX x * ∏ i : Fin N, s.1 (x i) (snocSeq hN u z i) = 0 := by
          simpa [supJointModel_apply, iidFeaturePMF_apply] using hxy
        rw [hck hfw z s, h0, mul_zero, mul_zero, ENNReal.toReal_zero, zero_mul, zero_mul, hxy,
          ENNReal.toReal_zero, zero_mul, mul_zero]
      have hsp := supJointModel_eq_prefix_mul hN PX s.1 x (snocSeq hN u z)
      have hxy' := hsp ▸ hxy
      rw [prod_prefix_snocSeq hN x (fun a b ↦ s.1 a b) u z, testOutcome_snocSeq] at hxy'
      have hx_ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy').1).1
      have hpre_ne := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy').1).2
      have hQ_ne : supMixturePredictor hN p (x, u) z ≠ 0 := by
        simpa [batchPrefix_snocSeq, testOutcome_snocSeq] using
          supMixturePredictor_ne_zero_of_support hN PX hp hps hxy
      have hprod : ((ρ.condKernel (x, u)).fst.prod (ρ.condKernel (x, u)).snd) {(z, s)} =
          supMixturePredictor hN p (x, u) z * (ρ.condKernel (x, u)).snd {s} := by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, hck_fst hfw,
          PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]
      have hpos : ∀ {a : ℝ≥0∞}, a ≠ 0 → a ≠ ∞ → a.toReal ≠ 0 :=
        fun ha0 hat ↦ (ENNReal.toReal_pos ha0 hat).ne'
      have hpre_top : (∏ i : Fin (N - 1), s.1 (x ⟨i.1, by omega⟩) (u i)) ≠ ∞ :=
        ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _
      have hfw_r := hpos hfw (measure_ne_top _ _)
      have hps_r := hpos hps (PMF.apply_ne_top _ _)
      have hx_r := hpos hx_ne (PMF.apply_ne_top _ _)
      have hpre_r := hpos hpre_ne hpre_top
      have hQ_r := hpos hQ_ne (PMF.apply_ne_top _ _)
      rw [hprod, hck hfw z s, hck_snd s hfw, prod_fin_snocSeq hN x s.1 u, hsp,
        prod_prefix_snocSeq hN x (fun a b ↦ s.1 a b) u z, testOutcome_snocSeq]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
      have hratio : (ρ.fst {(x, u)}).toReal⁻¹ * ((p s.1).toReal * ((iidFeaturePMF N PX x).toReal *
            ((∏ i : Fin (N - 1), s.1 (x ⟨i.1, by omega⟩) (u i)).toReal *
              (s.1 (testOutcome hN x) z).toReal))) /
          ((supMixturePredictor hN p (x, u) z).toReal * ((ρ.fst {(x, u)}).toReal⁻¹ *
            ((p s.1).toReal * ((iidFeaturePMF N PX x).toReal *
              (∏ i : Fin (N - 1), s.1 (x ⟨i.1, by omega⟩) (u i)).toReal)))) =
          (s.1 (testOutcome hN x) z).toReal / (supMixturePredictor hN p (x, u) z).toReal := by
        field_simp [hfw_r, hps_r, hx_r, hpre_r, hQ_r]
      rw [hratio]; field_simp [hfw_r]
    rw [hres.1, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_mul hres.2, hprod_eq]
    exact ⟨rfl, hprod_eq ▸ mul_nonneg hres.2 ENNReal.toReal_nonneg⟩
  have hrhs : ∀ w, klDiv (ρ.condKernel w) ((ρ.condKernel w).fst.prod (ρ.condKernel w).snd) *
      ρ.fst {w} = ENNReal.ofReal (F w) ∧ 0 ≤ F w := fun w ↦ by
    by_cases hfw : ρ.fst {w} = 0
    · have hF0 : F w = 0 := Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun s _ ↦ by
        rcases mul_eq_zero.mp (supJointModel_snocSeq_eq_zero_of_prefix_zero hN PX hp
          (hfst w.1 w.2 ▸ hfw) z s.2) with h | h <;> simp [h]
      rw [hfw, hF0, mul_zero, ENNReal.ofReal_zero]; exact ⟨rfl, le_rfl⟩
    · exact hF_eq hfw
  have hsupp_s : ∀ s : hp.toFinset, ∀ xy : (Fin N → X) × (Fin N → Y),
      supJointModel N PX s.1 xy ≠ 0 →
        supMixturePredictor hN p (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0 :=
    fun s _ hxy ↦ supMixturePredictor_ne_zero_of_support hN PX hp
      ((PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp s.2)) hxy
  have hlhs : ∀ s : hp.toFinset, p s.1 * supCondKLDivPred hN PX s.1 (supMixturePredictor hN p) =
      ENNReal.ofReal (∑ xy : (Fin N → X) × (Fin N → Y), (p s.1).toReal *
        ((supJointModel N PX s.1 xy).toReal * Real.log ((s.1 (testOutcome hN xy.1)
          (testOutcome hN xy.2)).toReal / (supMixturePredictor hN p (xy.1, batchPrefix hN xy.2)
            (testOutcome hN xy.2)).toReal))) := fun s ↦ by
    rw [(supCondKLDivPred_eq_ofReal_sum hN (hsupp_s s)).1,
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Finset.mul_sum]
  have hnonneg_lhs : ∀ s ∈ (Finset.univ : Finset hp.toFinset), 0 ≤ ∑ xy : (Fin N → X) ×
      (Fin N → Y), (p s.1).toReal * ((supJointModel N PX s.1 xy).toReal *
      Real.log ((s.1 (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
        (supMixturePredictor hN p (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal)) := by
    intro s _; rw [← Finset.mul_sum]
    exact mul_nonneg ENNReal.toReal_nonneg (supCondKLDivPred_eq_ofReal_sum hN (hsupp_s s)).2
  rw [supPriorCondMutualInfo_of_finite hN PX p hp, condMutualInfoRV_def,
    show (∫⁻ w, mutualInfo (ρ.condKernel w) ∂ρ.fst) = ∑ w, klDiv (ρ.condKernel w)
      ((ρ.condKernel w).fst.prod (ρ.condKernel w).snd) * ρ.fst {w} by
      rw [lintegral_fintype]; exact Finset.sum_congr rfl fun w _ ↦ by rw [mutualInfo_def],
    priorExpectation_eq_sum p hp, ← Finset.sum_coe_sort hp.toFinset]
  simp_rw [fun w ↦ (hrhs w).1, hlhs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ (hrhs w).2),
    ← ENNReal.ofReal_sum_of_nonneg hnonneg_lhs]
  congr 1; dsimp only [F]; rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type]
  simp_rw [seqSplitEquiv_symm_apply, batchPrefix_snocSeq, testOutcome_snocSeq]

private lemma priorExpectation_supCondKLDivPred_ge
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (p : PMF (X → PMF Y)) (hp : p.support.Finite)
    (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    supPriorCondMutualInfo hN PX p ≤
      priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Q) := by
  rw [supPriorCondMutualInfo_eq_priorExpectation_supCondKLDivPred hN PX p hp]
  classical
  by_cases hQ : ∀ s : hp.toFinset, p s.1 ≠ 0 →
      ∀ xy : (Fin N → X) × (Fin N → Y), supJointModel N PX s.1 xy ≠ 0 →
        Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0
  · have hsupp : ∀ P ∈ hp.toFinset, p P ≠ 0 :=
      fun P hP ↦ (PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp hP)
    have hR_ne : priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Q) ≠ ∞ :=
      priorExpectation_ne_top_of_forall hp fun P hP ↦
        (supCondKLDivPred_eq_ofReal_sum hN (hQ ⟨P, hP⟩ (hsupp P hP))).1 ▸ ENNReal.ofReal_ne_top
    rw [← ENNReal.toReal_le_toReal (priorExpectation_supMix_ne_top hN PX hp) hR_ne, ← sub_nonneg,
      toReal_priorExpectation hp (fun P hP ↦
        (supCondKLDivPred_eq_ofReal_sum hN (hQ ⟨P, hP⟩ (hsupp P hP))).1 ▸ ENNReal.ofReal_ne_top),
      toReal_priorExpectation hp (fun P hP ↦ (supCondKLDivPred_eq_ofReal_sum hN fun _ hxy ↦
        supMixturePredictor_ne_zero_of_support hN PX hp (hsupp P hP) hxy).1 ▸
          ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
    have h1 : ∀ P ∈ hp.toFinset, (p P).toReal * (supCondKLDivPred hN PX P Q).toReal -
          (p P).toReal * (supCondKLDivPred hN PX P (supMixturePredictor hN p)).toReal =
        (p P).toReal * ∑ xy : (Fin N → X) × (Fin N → Y), (supJointModel N PX P xy).toReal *
          Real.log ((supMixturePredictor hN p (xy.1, batchPrefix hN xy.2)
            (testOutcome hN xy.2)).toReal /
            (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal) := fun P hP ↦ by
      have hP0 := hsupp P hP; have hQs := hQ ⟨P, hP⟩ hP0
      have hms : ∀ xy, supJointModel N PX P xy ≠ 0 →
          supMixturePredictor hN p (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0 :=
        fun _ hxy ↦ supMixturePredictor_ne_zero_of_support hN PX hp hP0 hxy
      rw [(supCondKLDivPred_eq_ofReal_sum hN hQs).1, (supCondKLDivPred_eq_ofReal_sum hN hms).1,
        ENNReal.toReal_ofReal (supCondKLDivPred_eq_ofReal_sum hN hQs).2,
        ENNReal.toReal_ofReal (supCondKLDivPred_eq_ofReal_sum hN hms).2,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun xy _ ↦ ?_
      by_cases hPxy : supJointModel N PX P xy = 0; · simp [hPxy]
      have hcp := ENNReal.toReal_pos
        (mul_ne_zero_iff.mp (supJointModel_eq_prefix_mul hN PX P xy.1 xy.2 ▸ hPxy)).2
        (PMF.apply_ne_top _ _)
      have hQp := ENNReal.toReal_pos (hQs xy hPxy) (PMF.apply_ne_top _ _)
      have hmp := ENNReal.toReal_pos (hms xy hPxy) (PMF.apply_ne_top _ _)
      rw [← mul_sub, Real.log_div hcp.ne' hQp.ne', Real.log_div hcp.ne' hmp.ne',
        Real.log_div hmp.ne' hQp.ne']; ring
    rw [Finset.sum_congr rfl h1]
    have hre : (∑ P ∈ hp.toFinset, (p P).toReal * ∑ xy : (Fin N → X) × (Fin N → Y),
          (supJointModel N PX P xy).toReal * Real.log ((supMixturePredictor hN p
            (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal /
            (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal)) =
        ∑ x : Fin N → X, ∑ u : Fin (N - 1) → Y, ∑ z : Y, ∑ P ∈ hp.toFinset,
          (p P).toReal * ((supJointModel N PX P (x, snocSeq hN u z)).toReal *
            Real.log ((supMixturePredictor hN p (x, u) z).toReal / (Q (x, u) z).toReal)) := by
      simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := hp.toFinset)]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type,
        seqSplitEquiv_symm_apply, batchPrefix_snocSeq, testOutcome_snocSeq]
      rw [Finset.sum_comm (s := hp.toFinset)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm (s := hp.toFinset)
    rw [hre]; refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun u _ ↦ ?_
    by_cases hpre : iidFeaturePMF N PX x * (∑' P_φ : X → PMF Y,
        p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i)) = 0
    · exact Finset.sum_nonneg fun z _ ↦ ge_of_eq (Finset.sum_eq_zero fun P hP ↦ by
        have h0 := congrArg ENNReal.toReal (supJointModel_snocSeq_eq_zero_of_prefix_zero hN PX hp
          hpre z hP)
        rw [ENNReal.toReal_mul, ENNReal.toReal_zero] at h0; rw [← mul_assoc, h0, zero_mul])
    · have hx_ne := (mul_ne_zero_iff.mp hpre).1; have hden := (mul_ne_zero_iff.mp hpre).2
      set den := ∑' P_φ : X → PMF Y, p P_φ * ∏ i : Fin (N - 1), P_φ (x ⟨i.1, by omega⟩) (u i)
      have hden_r := (ENNReal.toReal_pos hden (supMixturePrefixProb_ne_top hN p x u)).ne'
      have heq : ∑ z : Y, ∑ P ∈ hp.toFinset, (p P).toReal *
            ((supJointModel N PX P (x, snocSeq hN u z)).toReal *
              Real.log ((supMixturePredictor hN p (x, u) z).toReal / (Q (x, u) z).toReal)) =
          (iidFeaturePMF N PX x).toReal * den.toReal * discreteKLDiv
            (fun z ↦ (supMixturePredictor hN p (x, u) z).toReal) (fun z ↦ (Q (x, u) z).toReal) :=
        by
        rw [discreteKLDiv_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
        rw [supMixturePredictor_apply_of_ne_zero hN p hden, ENNReal.toReal_div,
          supMixtureChannelProb_def, tsum_pmf_mul_eq_sum p hp, ENNReal.toReal_sum
            (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _)),
          mul_assoc, mul_div_cancel₀ _ hden_r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [supJointModel_apply, iidFeaturePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]; ring
      rw [heq]; refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
          (PMF.sum_toReal_eq_one _) (PMF.sum_toReal_eq_one _) fun z hQz ↦ ?_)
      have hQz0 : Q (x, u) z = 0 := by
        by_contra hne; exact ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩ hQz
      have hmix0 : supMixtureChannelProb p x (snocSeq hN u z) = 0 := by
        rw [supMixtureChannelProb_def, tsum_pmf_mul_eq_sum p hp]
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        have hPz : ∏ i : Fin N, P (x i) (snocSeq hN u z i) = 0 := by
          by_contra hne
          have hq := hQ ⟨P, hP⟩ (hsupp P hP) (x, snocSeq hN u z) (by
            rw [supJointModel_apply]
            exact mul_ne_zero (by simpa [iidFeaturePMF_apply] using hx_ne) hne)
          simp only [batchPrefix_snocSeq, testOutcome_snocSeq] at hq; exact hq hQz0
        simp [hPz]
      rw [supMixturePredictor_apply_of_ne_zero hN p hden, hmix0, ENNReal.zero_div,
        ENNReal.toReal_zero]
  · push Not at hQ; obtain ⟨s₀, hp0, xy₀, hxy₀, hQ0⟩ := hQ
    have htop : priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Q) = ∞ := by
      rw [priorExpectation_eq_sum p hp, ← top_le_iff]
      exact (ENNReal.mul_eq_top.mpr
          (Or.inl ⟨hp0, supCondKLDivPred_eq_top_of_not_ac hN hxy₀ hQ0⟩)).symm.le.trans
        (Finset.single_le_sum (f := fun P ↦ p P * supCondKLDivPred hN PX P Q)
          (fun _ _ ↦ zero_le) s₀.2)
    rw [htop]; exact le_top

/-- **Supervised universal mixture predictor optimality**: for any finitely supported prior `p`,
`supMixturePredictor hN p` attains `supRegretObjective hN PX Θ p` and minimizes expected
worst-case regret over all supervised predictors `Q` (`arXiv:2405.07252v1`, Theorem 6,
`main.tex:859-864`). -/
theorem thmSupervised_universal_predictor
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) {PX : PMF X} {Θ : Set (X → PMF Y)}
    {p : PMF (X → PMF Y)} (hp : p.support.Finite) :
    ((priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ (supMixturePredictor hN p)) :
        EReal) - (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal) =
        supRegretObjective hN PX Θ p) ∧
    ∀ Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y,
      supRegretObjective hN PX Θ p ≤
        (priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Q) : EReal) -
          (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal) :=
  ⟨by rw [supRegretObjective_def, supPriorCondMutualInfo_eq_priorExpectation_supCondKLDivPred
      hN PX p hp],
   fun Q ↦ by
    rw [supRegretObjective_def]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (priorExpectation_supCondKLDivPred_ge hN PX p hp Q)) le_rfl⟩

end MixtureOptimality

section MinimaxTheorem
variable {X Y : Type*}

private lemma continuousOn_sum {ι α : Type*} [TopologicalSpace α] {s : Set α}
    (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    exact ((hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun x _ ↦ by rw [Finset.sum_insert ha]; rfl

private lemma convexOn_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | @insert a t ha ih =>
    exact ((hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun x _ ↦ by rw [Finset.sum_insert ha]; rfl

private lemma forall_ne_top_of_priorExpectation_ne_top {α : Type*} {p : PMF α}
    (hp : p.support.Finite) {g : α → ℝ≥0∞} (hg : priorExpectation p g ≠ ∞) :
    ∀ a ∈ hp.toFinset, p a ≠ 0 → g a ≠ ∞ := fun _ ha hpa hinf ↦
  hg ((top_le_iff.mp ((ENNReal.mul_eq_top.mpr (Or.inl ⟨hpa, hinf⟩)).symm.le.trans
    ((priorExpectation_eq_sum p hp g) ▸ Finset.single_le_sum
      (f := fun a' ↦ p a' * g a') (fun _ _ ↦ zero_le) ha))))

private lemma epsSimplex_convex_compact {W Y : Type*} [Fintype Y] {ε : ℝ}
    (hε : 0 < ε) :
    let S : Set (W → Y → ℝ) :=
      Set.pi Set.univ fun _ ↦ {q : Y → ℝ | (∀ z, ε ≤ q z) ∧ ∑ z : Y, q z = 1}
    Convex ℝ S ∧ IsCompact S := by
  refine ⟨convex_pi fun _ _ q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ⟨fun z ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hq₁.1 z) ha, mul_le_mul_of_nonneg_left (hq₂.1 z) hb],
    by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq₁.2, hq₂.2, mul_one, hab]⟩,
    isCompact_univ_pi fun _ ↦ IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      ((by rw [Set.ofPred_forall]; exact isClosed_iInter fun z ↦
        isClosed_le continuous_const (continuous_apply z) :
        IsClosed {q : Y → ℝ | ∀ z : Y, ε ≤ q z}).inter
        (isClosed_eq (continuousOn_univ.mp (continuousOn_sum Finset.univ _ fun z _ ↦
          (continuous_apply z).continuousOn)) continuous_const))
      (fun q hq z _ ↦ ⟨hε.le.trans (hq.1 z), (Finset.single_le_sum (f := q)
        (fun z' _ ↦ hε.le.trans (hq.1 z')) (Finset.mem_univ z)).trans_eq hq.2⟩)⟩

private lemma klTerm_convex_continuous {W Y : Type*} {S : Set (W → Y → ℝ)} (hS : Convex ℝ S)
    (hpos : ∀ q ∈ S, ∀ w z, 0 < q w z) (c : ℝ) (hc : 0 ≤ c) (p : ℝ) (hp : 0 < p) (w : W)
    (z : Y) : ConvexOn ℝ S (fun q : W → Y → ℝ ↦ c * Real.log (p / q w z)) ∧
      ContinuousOn (fun q : W → Y → ℝ ↦ c * Real.log (p / q w z)) S := by
  have hconc : ConcaveOn ℝ S (fun q : W → Y → ℝ ↦ Real.log (q w z)) :=
    ⟨hS, fun _ h₁ _ h₂ _ _ ha hb hab ↦ strictConcaveOn_log_Ioi.concaveOn.2
      (hpos _ h₁ w z) (hpos _ h₂ w z) ha hb hab⟩
  refine ⟨((convexOn_const (c * Real.log p) hS).add (hconc.smul hc).neg).congr fun q hq ↦ by
    change _ + -(c * Real.log (q w z)) = _
    rw [Real.log_div hp.ne' (hpos q hq w z).ne']; ring,
    ContinuousOn.mul continuousOn_const (ContinuousOn.log (ContinuousOn.div continuousOn_const
      ((continuous_apply z).comp (continuous_apply w)).continuousOn
      fun q hq ↦ (hpos q hq w z).ne') fun q hq ↦ (div_pos hp (hpos q hq w z)).ne')⟩

private lemma supRegret_eq_sub_supCondSetDiv [Fintype X] [Fintype Y] {N : ℕ} (hN : 1 ≤ N)
    (PX : PMF X) (P_φ : X → PMF Y) (Θ : Set (X → PMF Y)) (hΘ : Θ.Nonempty)
    (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) :
    (⨆ P_θ ∈ Θ, supRegret hN PX P_φ P_θ Q) =
      (supCondKLDivPred hN PX P_φ Q : EReal) - (supCondSetDiv PX P_φ Θ : EReal) := by
  refine le_antisymm (iSup₂_le fun P_θ hθ ↦ EReal.sub_le_sub le_rfl
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (supCondSetDiv_le_of_mem PX P_φ hθ))) ?_
  by_cases htopQ : supCondKLDivPred hN PX P_φ Q = ∞
  · by_cases htopS : supCondSetDiv PX P_φ Θ = ∞
    · obtain ⟨P_θ, hθ⟩ := hΘ
      have htopθ := top_le_iff.mp (htopS.symm.le.trans (supCondSetDiv_le_of_mem PX P_φ hθ))
      rw [htopQ, htopS, EReal.coe_ennreal_top]
      exact le_iSup₂_of_le P_θ hθ (by rw [supRegret_def, htopQ, htopθ, EReal.coe_ennreal_top])
    · rw [htopQ, EReal.coe_ennreal_top, EReal.top_sub (by simpa using htopS)]
      obtain ⟨P_θ, hθ, hfin⟩ : ∃ P_θ ∈ Θ, supCondKLDivChannel PX P_φ P_θ ≠ ∞ := by
        by_contra hnone; push Not at hnone
        exact htopS (top_le_iff.mp (le_iInf₂ fun P_θ hθ ↦ (hnone P_θ hθ).ge))
      exact le_iSup₂_of_le P_θ hθ (by
        rw [supRegret_def, htopQ, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hfin)])
  · by_cases htopS : supCondSetDiv PX P_φ Θ = ∞
    · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
    · rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub]
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hc (not_lt_of_ge le_top)
      | coe r =>
        set ε : ℝ := (supCondKLDivPred hN PX P_φ Q).toReal - (supCondSetDiv PX P_φ Θ).toReal - r
        have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
        obtain ⟨P_θ, hθ, hPθ⟩ : ∃ P_θ ∈ Θ,
            supCondKLDivChannel PX P_φ P_θ < supCondSetDiv PX P_φ Θ + ENNReal.ofReal ε := by
          by_contra hnone; push Not at hnone
          exact (ENNReal.lt_add_right htopS (ENNReal.ofReal_pos.mpr hε).ne').not_ge
            (le_iInf₂ fun P_θ hθ ↦ hnone P_θ hθ)
        refine le_trans ?_ (le_iSup₂_of_le P_θ hθ le_rfl)
        rw [supRegret_def, ← EReal.coe_ennreal_toReal htopQ,
          ← EReal.coe_ennreal_toReal hPθ.ne_top, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have h1 := ENNReal.toReal_strict_mono
          (ENNReal.add_ne_top.mpr ⟨htopS, ENNReal.ofReal_ne_top⟩) hPθ
        rw [ENNReal.toReal_add htopS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
        linarith

private lemma priorExpectation_sub_le_iSup_of_isFinPriorOn [Fintype X] [Fintype Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) {Φ : Set (X → PMF Y)} {p : PMF (X → PMF Y)}
    (hp : IsFinPriorOn Φ p) (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y)
    (Θ : Set (X → PMF Y)) :
    (priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Q) : EReal) -
      (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal) ≤
      ⨆ P_φ ∈ Φ, ((supCondKLDivPred hN PX P_φ Q : EReal) - (supCondSetDiv PX P_φ Θ : EReal)) := by
  by_cases htopS : priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) = ∞
  · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  have hS_fin := forall_ne_top_of_priorExpectation_ne_top hp.1 htopS
  by_cases htopQ : priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Q) = ∞
  · rw [priorExpectation_eq_sum p hp.1] at htopQ
    obtain ⟨P₀, hP₀, hP₀_top⟩ : ∃ P₀ ∈ hp.1.toFinset, p P₀ * supCondKLDivPred hN PX P₀ Q = ∞ := by
      by_contra hnone; push Not at hnone
      exact (ENNReal.sum_lt_top.mpr fun P hP ↦ lt_top_iff_ne_top.mpr (hnone P hP)).ne htopQ
    have hp0 : p P₀ ≠ 0 := fun h0 ↦ by simp [h0] at hP₀_top
    have hQ0_top : supCondKLDivPred hN PX P₀ Q = ∞ := by
      by_contra hfin; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hfin hP₀_top
    refine le_iSup₂_of_le P₀ (hp.2 (hp.1.mem_toFinset.mp hP₀)) ?_
    rw [hQ0_top, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hS_fin P₀ hP₀ hp0)]
    exact le_top
  have hQ_fin := forall_ne_top_of_priorExpectation_ne_top hp.1 htopQ
  set M : EReal := ⨆ P_φ ∈ Φ,
    ((supCondKLDivPred hN PX P_φ Q : EReal) - (supCondSetDiv PX P_φ Θ : EReal))
  by_cases hM_top : M = ⊤; · rw [hM_top]; exact le_top
  obtain ⟨P₁, hP₁⟩ := p.support_nonempty
  have hM_bot : M ≠ ⊥ := by
    have hle : ((supCondKLDivPred hN PX P₁ Q : EReal) - (supCondSetDiv PX P₁ Θ : EReal)) ≤ M :=
      le_iSup₂_of_le P₁ (hp.2 hP₁) le_rfl
    have hp1 := (PMF.mem_support_iff _ _).mp hP₁
    rw [← EReal.coe_ennreal_toReal (hQ_fin P₁ (hp.1.mem_toFinset.mpr hP₁) hp1),
      ← EReal.coe_ennreal_toReal (hS_fin P₁ (hp.1.mem_toFinset.mpr hP₁) hp1),
      ← EReal.coe_sub] at hle
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub,
    ← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff,
    toReal_priorExpectation hp.1 (fun P hP ↦ hQ_fin P hP ((PMF.mem_support_iff _ _).mp
      (hp.1.mem_toFinset.mp hP))),
    toReal_priorExpectation hp.1 (fun P hP ↦ hS_fin P hP ((PMF.mem_support_iff _ _).mp
      (hp.1.mem_toFinset.mp hP))),
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc ∑ P ∈ hp.1.toFinset, (p P).toReal *
          ((supCondKLDivPred hN PX P Q).toReal - (supCondSetDiv PX P Θ).toReal)
      ≤ ∑ P ∈ hp.1.toFinset, (p P).toReal * M.toReal := by
        refine Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hp0 := (PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hP)
        have h1 := (le_iSup₂_of_le P (hp.2 (hp.1.mem_toFinset.mp hP)) le_rfl).trans_eq
          (EReal.coe_toReal hM_top hM_bot).symm
        rwa [← EReal.coe_ennreal_toReal (hQ_fin P hP hp0),
          ← EReal.coe_ennreal_toReal (hS_fin P hP hp0), ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at h1
    _ = M.toReal := by rw [← Finset.sum_mul, sum_prior_toReal_eq_one hp.1, one_mul]

private lemma mix_uniform_ne_zero [Fintype Y] [Nonempty Y] {N : ℕ}
    (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hδ1 : δ + (1 - δ) = 1) (w : (Fin N → X) × (Fin (N - 1) → Y)) (z : Y) :
    ((PMF.uniformFintype Y).mix hδ1 (Q w)) z ≠ 0 := by
  simp only [PMF.mix_apply, PMF.uniformFintype_apply]
  exact (add_pos_of_pos_of_nonneg (ENNReal.mul_pos (ENNReal.coe_pos.mpr hδ0).ne'
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) zero_le).ne'

private lemma supCondKLDivPred_mix_uniform_le [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) (P_φ : X → PMF Y)
    (Q : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hQ : ∀ xy : (Fin N → X) × (Fin N → Y), supJointModel N PX P_φ xy ≠ 0 →
      Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0) :
    let δ₀ : ℝ≥0 := ⟨δ, hδ0.le⟩
    have hδ_sum : δ₀ + (1 - δ₀) = 1 :=
      Subtype.ext ((congrArg (δ + ·) (NNReal.coe_sub (show δ₀ ≤ 1 from hδ1.le))).trans
        (add_sub_cancel _ _))
    (supCondKLDivPred hN PX P_φ (fun w ↦ (PMF.uniformFintype Y).mix hδ_sum (Q w))).toReal ≤
      (supCondKLDivPred hN PX P_φ Q).toReal - Real.log (1 - δ) := by
  intro δ₀ hδ_sum
  let Qδ : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y :=
    fun w ↦ (PMF.uniformFintype Y).mix hδ_sum (Q w)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hQδ : ∀ xy : (Fin N → X) × (Fin N → Y), supJointModel N PX P_φ xy ≠ 0 →
      Qδ (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0 :=
    fun _ _ ↦ mix_uniform_ne_zero Q (Subtype.coe_lt_coe.mp (show (0 : ℝ≥0).1 < δ₀.1 from hδ0))
      hδ_sum _ _
  rw [(supCondKLDivPred_eq_ofReal_sum hN hQδ).1, (supCondKLDivPred_eq_ofReal_sum hN hQ).1,
    ENNReal.toReal_ofReal (supCondKLDivPred_eq_ofReal_sum hN hQδ).2,
    ENNReal.toReal_ofReal (supCondKLDivPred_eq_ofReal_sum hN hQ).2]
  have hterm : ∀ xy : (Fin N → X) × (Fin N → Y), (supJointModel N PX P_φ xy).toReal *
      Real.log ((P_φ (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
        (Qδ (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal) ≤
      (supJointModel N PX P_φ xy).toReal *
        Real.log ((P_φ (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
          (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal) -
        (supJointModel N PX P_φ xy).toReal * Real.log (1 - δ) := fun xy ↦ by
    by_cases hPxy : supJointModel N PX P_φ xy = 0; · simp [hPxy]
    have hsp := supJointModel_eq_prefix_mul hN PX P_φ xy.1 xy.2
    have hcp := ENNReal.toReal_pos (mul_ne_zero_iff.mp (hsp ▸ hPxy)).2 (PMF.apply_ne_top _ _)
    have hQp := ENNReal.toReal_pos (hQ xy hPxy) (PMF.apply_ne_top _ _)
    have hQδp := ENNReal.toReal_pos (hQδ xy hPxy) (PMF.apply_ne_top _ _)
    have hge : (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal * (1 - δ) ≤
        (Qδ (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal := by
      simp only [Qδ, PMF.mix_apply]
      have hle : ((1 - δ₀ : ℝ≥0) : ℝ≥0∞) * Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≤
          (δ₀ : ℝ≥0∞) * PMF.uniformFintype Y (testOutcome hN xy.2) +
            ((1 - δ₀ : ℝ≥0) : ℝ≥0∞) * Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) :=
        le_add_self
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _),
         ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)⟩) hle
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub (show δ₀ ≤ 1 from hδ1.le),
        mul_comm] at htoReal
    have hdiv : (P_φ (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
          (Qδ (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal ≤
        ((P_φ (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
          (Q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)).toReal) / (1 - δ) := by
      rw [div_div, div_le_div_iff₀ hQδp (mul_pos hQp h1δ)]
      exact mul_le_mul_of_nonneg_left hge hcp.le
    have hlog := (Real.log_le_log (div_pos hcp hQδp) hdiv).trans_eq
      (Real.log_div (div_pos hcp hQp).ne' h1δ.ne')
    exact (mul_le_mul_of_nonneg_left hlog ENNReal.toReal_nonneg).trans_eq (by ring)
  refine (Finset.sum_le_sum fun xy _ ↦ hterm xy).trans_eq ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma exists_sup_minimax_upper_bound [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) {Θ Φ : Set (X → PMF Y)}
    (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    minimaxSupRegret hN PX Θ Φ ≤
      ⨆ (p : PMF (X → PMF Y)) (_ : IsFinPriorOn Φ p), supRegretObjective hN PX Θ p := by
  classical
  let E := (X → PMF Y) →₀ ℝ
  let _ : TopologicalSpace E := moduleTopology ℝ E
  have _ : IsModuleTopology ℝ E := ⟨rfl⟩
  have _ : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let F := ((Fin N → X) × (Fin (N - 1) → Y)) → (Y → ℝ)
  let Φfin : Set (X → PMF Y) := {P_φ ∈ Φ | supCondSetDiv PX P_φ Θ ≠ ∞}
  let mass : E →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ ↦ (1 : ℝ))
  have hmass : ∀ x : E, mass x = x.sum fun _ r ↦ r := fun x ↦ by
    rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  let Priors : Set E :=
    {x : E | (∀ P, 0 ≤ x P) ∧ mass x = 1 ∧ (x.support : Set (X → PMF Y)) ⊆ Φfin}
  have hPriors_conv : Convex ℝ Priors := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
    ⟨fun P ↦ add_nonneg (mul_nonneg ha (hx₁.1 P)) (mul_nonneg hb (hx₂.1 P)),
     by rw [map_add, map_smul, map_smul, hx₁.2.1, hx₂.2.1, smul_eq_mul, smul_eq_mul,
       mul_one, mul_one, hab],
     fun P hP ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hP
      by_cases h1 : x₁ P = 0
      · exact hx₂.2.2 (Finsupp.mem_support_iff.mpr fun h2 ↦
          hP (by rw [h1, h2, mul_zero, zero_add, mul_zero]))
      · exact hx₁.2.2 (Finsupp.mem_support_iff.mpr h1)⟩
  have hprior_of_E : ∀ x ∈ Priors, ∃ p : PMF (X → PMF Y),
      IsFinPriorOn Φfin p ∧ (∀ P, (p P).toReal = x P) ∧ (∀ P, p P = 0 ↔ x P = 0) := by
    intro x hx
    have hsum1 : ∑' P : X → PMF Y, ENNReal.ofReal (x P) = 1 := by
      rw [tsum_eq_sum (s := x.support) fun P hP ↦ by simp [Finsupp.notMem_support_iff.mp hP],
        ← ENNReal.ofReal_sum_of_nonneg (fun P _ ↦ hx.1 P)]
      change ENNReal.ofReal (x.sum fun _ r ↦ r) = 1; rw [← hmass, hx.2.1, ENNReal.ofReal_one]
    let p : PMF (X → PMF Y) :=
      ⟨fun P ↦ ENNReal.ofReal (x P), CompleteLattice.summable.hasSum_iff.mpr hsum1⟩
    have hsupp : p.support ⊆ (x.support : Set (X → PMF Y)) := fun P hP ↦ Finset.mem_coe.mpr
      (Finsupp.mem_support_iff.mpr fun h0 ↦ (PMF.mem_support_iff _ _).mp hP
        (show ENNReal.ofReal (x P) = 0 by simp [h0]))
    exact ⟨p, ⟨x.support.finite_toSet.subset hsupp, hsupp.trans hx.2.2⟩,
      fun P ↦ ENNReal.toReal_ofReal (hx.1 P),
      fun P ↦ ENNReal.ofReal_eq_zero.trans ⟨fun h ↦ le_antisymm h (hx.1 P), fun h ↦ h.le⟩⟩
  have hmain_bound : ∀ δ : ℝ, 0 < δ → δ < 1 → minimaxSupRegret hN PX Θ Φ ≤
      (⨆ (p : PMF (X → PMF Y)) (_ : IsFinPriorOn Φ p), supRegretObjective hN PX Θ p) +
        ((-Real.log (1 - δ) : ℝ) : EReal) := by
    intro δ hδ0 hδ1
    let ε : ℝ := δ / (Fintype.card Y : ℝ)
    have hε : 0 < ε := div_pos hδ0 (Nat.cast_pos.mpr Fintype.card_pos)
    let Yε : Set F := Set.pi Set.univ fun _ ↦ {q : Y → ℝ | (∀ z, ε ≤ q z) ∧ ∑ z : Y, q z = 1}
    let predOf : F → ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y := fun q w ↦
      if hq : q ∈ Yε then PMF.ofFintype (fun z ↦ ENNReal.ofReal (q w z)) (by
        have hqw := hq w (Set.mem_univ w)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hε.le.trans (hqw.1 z)),
          hqw.2, ENNReal.ofReal_one])
      else PMF.uniformFintype Y
    have hpredOf_apply : ∀ {q : F}, q ∈ Yε → ∀ w z, (predOf q w z).toReal = q w z :=
      fun {q} hq w z ↦ by
      dsimp only [predOf]; rw [dite_eq_left hq, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (hε.le.trans ((hq w (Set.mem_univ w)).1 z))]
    have hpredOf_pos : ∀ {q : F}, q ∈ Yε → ∀ w z, 0 < q w z :=
      fun hq w z ↦ hε.trans_le ((hq w (Set.mem_univ w)).1 z)
    have hpredOf_ne : ∀ {q : F}, q ∈ Yε → ∀ w z, predOf q w z ≠ 0 := fun hq w z h0 ↦ by
      have h := congrArg ENNReal.toReal h0
      rw [hpredOf_apply hq, ENNReal.toReal_zero] at h; exact (hpredOf_pos hq w z).ne' h
    let ofPred : (((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y) → F := fun Q w z ↦ (Q w z).toReal
    have hunifF_mem : ofPred (fun _ ↦ PMF.uniformFintype Y) ∈ Yε := fun _ _ ↦ ⟨fun z ↦ by
      have hle : ε ≤ (Fintype.card Y : ℝ)⁻¹ := by
        dsimp only [ε]; rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) hδ1.le
      simpa [ofPred, PMF.uniformFintype_apply] using hle, PMF.sum_toReal_eq_one _⟩
    have ⟨hYε_conv, hYε_comp⟩ :=
      epsSimplex_convex_compact (W := (Fin N → X) × (Fin (N - 1) → Y)) (Y := Y) hε
    let phi : (X → PMF Y) → F → ℝ := fun P q ↦
      if P ∈ Φfin then ∑ xy : (Fin N → X) × (Fin N → Y), (supJointModel N PX P xy).toReal *
        Real.log ((P (testOutcome hN xy.1) (testOutcome hN xy.2)).toReal /
          q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)) - (supCondSetDiv PX P Θ).toReal
      else 0
    have hphi_eq : ∀ {P : X → PMF Y} (hP : P ∈ Φfin) {q : F} (hq : q ∈ Yε), (phi P q : EReal) =
        (supCondKLDivPred hN PX P (predOf q) : EReal) - (supCondSetDiv PX P Θ : EReal) :=
      fun {P} hP {q} hq ↦ by
      have hdiv := supCondKLDivPred_eq_ofReal_sum hN (fun _ _ ↦ hpredOf_ne hq _ _ :
        ∀ xy, supJointModel N PX P xy ≠ 0 →
          predOf q (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0)
      rw [← EReal.coe_ennreal_toReal (hdiv.1 ▸ ENNReal.ofReal_ne_top), hdiv.1,
        ← EReal.coe_ennreal_toReal hP.2, ← EReal.coe_sub, ENNReal.toReal_ofReal hdiv.2]
      simp_rw [hpredOf_apply hq]; simp [phi, hP]
    let L : E → F → ℝ := fun x q ↦ -(x.sum fun P r ↦ r * phi P q)
    have hL_lin : ∀ q, ∃ ℓ : E →ₗ[ℝ] ℝ, (fun x ↦ L x q) = ℓ := fun q ↦
      ⟨-(Finsupp.linearCombination ℝ (fun P ↦ phi P q)), by
        ext x; simp only [L, LinearMap.neg_apply, Finsupp.sum, neg_inj]; rfl⟩
    have hL_cont_x : ∀ q ∈ Yε, ContinuousOn (fun x ↦ L x q) Priors := fun q _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hL_lin q; rw [hℓ]
      exact (IsModuleTopology.continuous_of_linearMap ℓ).continuousOn
    have hL_conv : ∀ q ∈ Yε, ConvexOn ℝ Priors (fun x ↦ L x q) := fun q _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hL_lin q; rw [hℓ]; exact ℓ.convexOn hPriors_conv
    have hphi_conv_cont : ∀ P : X → PMF Y,
        ConvexOn ℝ Yε (fun q ↦ phi P q) ∧ ContinuousOn (fun q ↦ phi P q) Yε := fun P ↦ by
      by_cases hP : P ∈ Φfin
      · have hterm : ∀ xy : (Fin N → X) × (Fin N → Y), ConvexOn ℝ Yε (fun q : F ↦
            (supJointModel N PX P xy).toReal * Real.log ((P (testOutcome hN xy.1)
              (testOutcome hN xy.2)).toReal / q (xy.1, batchPrefix hN xy.2)
                (testOutcome hN xy.2))) ∧ ContinuousOn (fun q : F ↦
            (supJointModel N PX P xy).toReal * Real.log ((P (testOutcome hN xy.1)
              (testOutcome hN xy.2)).toReal / q (xy.1, batchPrefix hN xy.2)
                (testOutcome hN xy.2))) Yε := fun xy ↦ by
          by_cases hPxy : supJointModel N PX P xy = 0
          · simp only [hPxy, ENNReal.toReal_zero, zero_mul]
            exact ⟨convexOn_const 0 hYε_conv, continuousOn_const⟩
          have hcp := ENNReal.toReal_pos
            (mul_ne_zero_iff.mp (supJointModel_eq_prefix_mul hN PX P xy.1 xy.2 ▸ hPxy)).2
            (PMF.apply_ne_top _ _)
          exact klTerm_convex_continuous hYε_conv (fun _ hq ↦ hpredOf_pos hq) _
            ENNReal.toReal_nonneg _ hcp (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2)
        have heq : (fun q ↦ phi P q) = fun q ↦ (∑ xy : (Fin N → X) × (Fin N → Y),
            (supJointModel N PX P xy).toReal * Real.log ((P (testOutcome hN xy.1)
              (testOutcome hN xy.2)).toReal / q (xy.1, batchPrefix hN xy.2)
                (testOutcome hN xy.2))) - (supCondSetDiv PX P Θ).toReal := by
          ext q; simp [phi, hP]
        exact ⟨heq ▸ (convexOn_sum hYε_conv Finset.univ _ fun xy _ ↦ (hterm xy).1).sub
          (concaveOn_const ((supCondSetDiv PX P Θ).toReal) hYε_conv),
          heq ▸ (continuousOn_sum Finset.univ _ fun xy _ ↦ (hterm xy).2).sub continuousOn_const⟩
      · simp only [phi, ite_eq_right_iff.mpr fun h ↦ False.elim (hP h)]
        exact ⟨convexOn_const 0 hYε_conv, continuousOn_const⟩
    have hL_cont_y : ∀ x ∈ Priors, ContinuousOn (fun q ↦ L x q) Yε := fun x _ ↦ by
      rw [show (fun q ↦ L x q) = fun q ↦ -(∑ P ∈ x.support, x P * phi P q) by
        ext q; simp [L, Finsupp.sum]]
      exact (continuousOn_sum x.support _ fun P _ ↦
        continuousOn_const.mul (hphi_conv_cont P).2).neg
    have hL_conc : ∀ x ∈ Priors, ConcaveOn ℝ Yε (fun q ↦ L x q) := fun x hx ↦ by
      rw [show (fun q ↦ L x q) = fun q ↦ -(∑ P ∈ x.support, x P * phi P q) by
        ext q; simp [L, Finsupp.sum]]
      exact (convexOn_sum hYε_conv x.support _ fun P _ ↦ (hphi_conv_cont P).1.smul (hx.1 P)).neg
    have hsion_swap : (⨅ q ∈ Yε, ⨆ x ∈ Priors, (-L x q : EReal)) =
        ⨆ x ∈ Priors, ⨅ q ∈ Yε, (-L x q : EReal) := by
      have hneg := congrArg Neg.neg (Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
        ⟨_, hunifF_mem⟩ hYε_conv hYε_comp hL_cont_x hL_conv hL_cont_y hL_conc)
      simpa only [EReal.neg_iSup, EReal.neg_iInf] using hneg
    have hminimax_le : minimaxSupRegret hN PX Θ Φ ≤ ⨅ q ∈ Yε, ⨆ x ∈ Priors, (-L x q : EReal) := by
      rw [minimaxSupRegret_def]; refine le_iInf₂ fun q hq ↦ iInf_le_of_le (predOf q) ?_
      refine iSup₂_le fun P_θ hθ ↦ iSup₂_le fun P_φ hφ ↦ ((le_iSup₂_of_le P_θ hθ le_rfl).trans_eq
        (supRegret_eq_sub_supCondSetDiv hN PX P_φ Θ hΘ (predOf q))).trans ?_
      by_cases hfin : supCondSetDiv PX P_φ Θ = ∞
      · rw [hfin, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
      have hx : Finsupp.single P_φ (1 : ℝ) ∈ Priors := ⟨fun P ↦ by
          rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp [hmass],
        by rw [Finsupp.support_single P_φ one_ne_zero, Finset.coe_singleton,
          Set.singleton_subset_iff]; exact ⟨hφ, hfin⟩⟩
      refine le_trans ?_ (le_iSup₂_of_le (Finsupp.single P_φ 1) hx le_rfl)
      rw [show (-L (Finsupp.single P_φ (1 : ℝ)) q : EReal) = (phi P_φ q : EReal) by simp [L],
        hphi_eq ⟨hφ, hfin⟩ hq]
    have hmaximin_le : (⨆ x ∈ Priors, ⨅ q ∈ Yε, (-L x q : EReal)) ≤
        (⨆ (p : PMF (X → PMF Y)) (_ : IsFinPriorOn Φ p), supRegretObjective hN PX Θ p) +
          ((-Real.log (1 - δ) : ℝ) : EReal) := by
      refine iSup₂_le fun x hx ↦ ?_
      obtain ⟨p, hp_fin, hp_real, hp_zero⟩ := hprior_of_E x hx
      have hpΦ : IsFinPriorOn Φ p := ⟨hp_fin.1, hp_fin.2.trans fun _ h ↦ h.1⟩
      have hQ_supp : ∀ P ∈ hp_fin.1.toFinset, ∀ xy : (Fin N → X) × (Fin N → Y),
          supJointModel N PX P xy ≠ 0 →
            supMixturePredictor hN p (xy.1, batchPrefix hN xy.2) (testOutcome hN xy.2) ≠ 0 :=
        fun P hP xy hxy ↦ supMixturePredictor_ne_zero_of_support hN PX hp_fin.1
          ((PMF.mem_support_iff _ _).mp (hp_fin.1.mem_toFinset.mp hP)) hxy
      let δ₀ : ℝ≥0 := ⟨δ, hδ0.le⟩
      have hδ₀_pos : 0 < δ₀ := Subtype.coe_lt_coe.mp (show (0 : ℝ≥0).1 < δ₀.1 from hδ0)
      have hδ_sum : δ₀ + (1 - δ₀) = 1 :=
        Subtype.ext ((congrArg (δ + ·) (NNReal.coe_sub (show δ₀ ≤ 1 from hδ1.le))).trans
          (add_sub_cancel _ _))
      let Qδ : ((Fin N → X) × (Fin (N - 1) → Y)) → PMF Y :=
        fun w ↦ (PMF.uniformFintype Y).mix hδ_sum (supMixturePredictor hN p w)
      have hqδ_mem : ofPred Qδ ∈ Yε := fun w _ ↦ ⟨fun z ↦ by
        simp only [ofPred, Qδ, PMF.mix_apply, PMF.uniformFintype_apply]
        have h1 : ε ≤ ((δ₀ : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ← div_eq_mul_inv]
          dsimp only [ε, δ₀]; exact le_rfl
        exact h1.trans (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
           ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)⟩) le_self_add),
        PMF.sum_toReal_eq_one _⟩
      have hpred_qδ : predOf (ofPred Qδ) = Qδ := by
        ext w z; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          hpredOf_apply hqδ_mem]
      have hQδ_top : ∀ P, supCondKLDivPred hN PX P Qδ ≠ ∞ := fun P ↦
        (supCondKLDivPred_eq_ofReal_sum hN fun _ _ ↦ show Qδ _ _ ≠ 0 from
          mix_uniform_ne_zero (supMixturePredictor hN p) hδ₀_pos hδ_sum _ _).1 ▸
            ENNReal.ofReal_ne_top
      have hS_ne := priorExpectation_ne_top_of_forall hp_fin.1
        fun P hP ↦ (hp_fin.2 (hp_fin.1.mem_toFinset.mp hP)).2
      have hQ_ne := priorExpectation_ne_top_of_forall hp_fin.1 fun P _ ↦ hQδ_top P
      have hsupp_eq : hp_fin.1.toFinset = x.support := Finset.ext fun P ↦ by
        simp [hp_fin.1.mem_toFinset, PMF.mem_support_iff, hp_zero P]
      have hobj_eq : (-L x (ofPred Qδ) : EReal) =
          (priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Qδ) : EReal) -
            (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal) := by
        rw [← EReal.coe_ennreal_toReal hQ_ne, ← EReal.coe_ennreal_toReal hS_ne, ← EReal.coe_sub,
          ← EReal.coe_neg, EReal.coe_eq_coe_iff,
          toReal_priorExpectation hp_fin.1 fun P _ ↦ hQδ_top P,
          toReal_priorExpectation hp_fin.1 fun P hP ↦ (hp_fin.2 (hp_fin.1.mem_toFinset.mp hP)).2,
          hsupp_eq, ← Finset.sum_sub_distrib]
        simp only [L, neg_neg, Finsupp.sum]
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        have hPfin : P ∈ Φfin := hx.2.2 (Finset.mem_coe.mpr hP)
        have h := hphi_eq hPfin hqδ_mem
        rw [hpred_qδ, ← EReal.coe_ennreal_toReal (hQδ_top P), ← EReal.coe_ennreal_toReal hPfin.2,
          ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
        rw [hp_real P, h]; ring
      refine le_trans (iInf₂_le_of_le (ofPred Qδ) hqδ_mem le_rfl) ?_; rw [hobj_eq]
      have hreal_bound : (priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Qδ)).toReal ≤
          (priorExpectation p (fun P_φ ↦
            supCondKLDivPred hN PX P_φ (supMixturePredictor hN p))).toReal +
            (-Real.log (1 - δ)) := by
        rw [toReal_priorExpectation hp_fin.1 fun P _ ↦ hQδ_top P,
          toReal_priorExpectation hp_fin.1 fun P hP ↦
            (supCondKLDivPred_eq_ofReal_sum hN (hQ_supp P hP)).1 ▸ ENNReal.ofReal_ne_top]
        calc ∑ P ∈ hp_fin.1.toFinset, (p P).toReal * (supCondKLDivPred hN PX P Qδ).toReal
            ≤ ∑ P ∈ hp_fin.1.toFinset, (p P).toReal *
                ((supCondKLDivPred hN PX P (supMixturePredictor hN p)).toReal -
                  Real.log (1 - δ)) :=
              Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left
                (supCondKLDivPred_mix_uniform_le hN PX P (supMixturePredictor hN p)
                  hδ0 hδ1 (hQ_supp P hP)) ENNReal.toReal_nonneg
          _ = _ := by
            simp_rw [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              sum_prior_toReal_eq_one hp_fin.1, one_mul]
      have hsub_le : (priorExpectation p (fun P_φ ↦ supCondKLDivPred hN PX P_φ Qδ) : EReal) -
          (priorExpectation p (fun P_φ ↦ supCondSetDiv PX P_φ Θ) : EReal) ≤
          supRegretObjective hN PX Θ p + ((-Real.log (1 - δ) : ℝ) : EReal) := by
        rw [← (thmSupervised_universal_predictor hN hp_fin.1).1, ← EReal.coe_ennreal_toReal hQ_ne,
          ← EReal.coe_ennreal_toReal hS_ne,
          ← EReal.coe_ennreal_toReal (priorExpectation_supMix_ne_top hN PX hp_fin.1),
          ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      exact hsub_le.trans (add_le_add (le_iSup₂_of_le p hpΦ le_rfl) le_rfl)
    exact (hminimax_le.trans hsion_swap.le).trans hmaximin_le
  set M := ⨆ (p : PMF (X → PMF Y)) (_ : IsFinPriorOn Φ p), supRegretObjective hN PX Θ p
  by_cases hM_top : M = ⊤; · rw [hM_top]; exact le_top
  have hM_bot : M ≠ ⊥ := by
    obtain ⟨P₀, hθ₀⟩ := hΘ
    have hreg0 : (0 : EReal) ≤ supRegretObjective hN PX Θ (PMF.pure P₀) := by
      rw [supRegretObjective_def, priorExpectation_pure, supCondSetDiv_eq_zero_of_mem PX hθ₀,
        EReal.coe_ennreal_zero, sub_zero]
      exact EReal.coe_ennreal_nonneg _
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (hreg0.trans (le_iSup₂_of_le (PMF.pure P₀) (isFinPriorOn_pure (hsub hθ₀)) le_rfl)))
  rw [← EReal.coe_toReal hM_top hM_bot]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact absurd hc (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    set gap : ℝ := r - M.toReal; have hgap : 0 < gap := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
    let δ : ℝ := min (1 / 2) (1 - Real.exp (-gap))
    have hδ0 : 0 < δ :=
      lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgap)))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hlog_le : -Real.log (1 - δ) ≤ gap := by
      have hge : Real.exp (-gap) ≤ 1 - δ := by
        have : δ ≤ 1 - Real.exp (-gap) := min_le_right _ _; linarith
      have h1 := Real.log_le_log (Real.exp_pos (-gap)) hge; rw [Real.log_exp] at h1; linarith
    refine (hmain_bound δ hδ0 hδ1).trans ?_
    rw [← EReal.coe_toReal hM_top hM_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Theorem 6 (Supervised Min-Max Regret Representation)** (`\label{thmRegret}`,
`main.tex:851-865`): for nonempty $\Theta \subseteq \Phi$ and known feature law `PX`,
$R^*_N(\Theta, \Phi) = \sup_{\pi} \left( I_\pi(Y_N; \Phi \mid X^N, Y^{N-1}) -
E_\pi[D_c(P_\phi \Vert \Theta)] \right)$. -/
theorem thmSupervised_minmax_regret
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (PX : PMF X) {Θ Φ : Set (X → PMF Y)}
    (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    minimaxSupRegret hN PX Θ Φ =
      ⨆ (p : PMF (X → PMF Y)) (_ : IsFinPriorOn Φ p), supRegretObjective hN PX Θ p := by
  refine le_antisymm (exists_sup_minimax_upper_bound hN PX hΘ hsub) (iSup₂_le fun p hp ↦ ?_)
  rw [minimaxSupRegret_def]
  refine le_iInf fun Q ↦ ((thmSupervised_universal_predictor hN hp.1).2 Q).trans ?_
  refine (priorExpectation_sub_le_iSup_of_isFinPriorOn hN PX hp Q Θ).trans ?_
  refine iSup₂_le fun P_φ hφ ↦ ?_
  rw [← supRegret_eq_sub_supCondSetDiv hN PX P_φ Θ hΘ Q]
  exact iSup₂_le fun P_θ hθ ↦ le_iSup₂_of_le P_θ hθ (le_iSup₂_of_le P_φ hφ le_rfl)

end MinimaxTheorem

section NonVacuity

private def bernPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - p)
    (by have hp1 : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp; simp [add_tsub_cancel_of_le hp1])

private def bscChannel (q : ℝ≥0) (hq : q ≤ 1) : Bool → PMF Bool :=
  fun x ↦ bernPMF (if x then 1 - q else q) (by split_ifs <;> [exact tsub_le_self; exact hq])

/-- **Non-vacuity witness for Theorem 6 under strict misspecification**: on `X = Bool`,
`Y = Bool`, `N = 2` with non-degenerate feature marginal `PX = bernoulli(1/2)` and binary symmetric
channels `Θ = {BSC(1/2)} ⊂ Φ = {BSC(1/2), BSC(1/4)}`, `supCondSetDiv` is finite and strictly
positive and Theorem 6 holds. -/
theorem exists_nondegenerate_supervised_batch :
    ∃ (PX : PMF Bool) (Θ Φ : Set (Bool → PMF Bool)),
      (∀ x : Bool, PX x ≠ 0) ∧ (∀ x : Bool, PX x ≠ 1) ∧ Θ.Nonempty ∧ Θ ⊂ Φ ∧
        ∃ P_φ ∈ Φ, 0 < supCondSetDiv PX P_φ Θ ∧ supCondSetDiv PX P_φ Θ ≠ ∞ ∧
          minimaxSupRegret (by decide : 1 ≤ 2) PX Θ Φ =
            ⨆ (p : PMF (Bool → PMF Bool)) (_ : IsFinPriorOn Φ p),
              supRegretObjective (by decide : 1 ≤ 2) PX Θ p := by
  have h12 : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  let PX := bernPMF (1 / 2) h12; let C₁ := bscChannel (1 / 2) h12; let C₂ := bscChannel (1 / 4) h14
  have hhalf : ∀ b : Bool, (bernPMF (1 / 2) h12 b).toReal = 1 / 2 := fun b ↦ by
    cases b <;> simp only [bernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    · rw [ENNReal.toReal_sub_of_le (by exact_mod_cast h12) ENNReal.one_ne_top]; norm_num
    · norm_num
  have hbern_ne : ∀ b : Bool, PX b ≠ 0 := fun b h0 ↦ by
    have := congrArg ENNReal.toReal h0; rw [hhalf b, ENNReal.toReal_zero] at this; norm_num at this
  have hPX_ne1 : ∀ x : Bool, PX x ≠ 1 := fun x h1 ↦ by
    have := congrArg ENNReal.toReal h1; rw [hhalf x, ENNReal.toReal_one] at this; norm_num at this
  have hC₁_val : ∀ x y : Bool, (C₁ x y).toReal = 1 / 2 := fun x y ↦ by
    cases x <;> cases y <;>
      simp only [C₁, bscChannel, bernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    all_goals
      try rw [ENNReal.toReal_sub_of_le (by exact_mod_cast h12) ENNReal.one_ne_top]
      try rw [ENNReal.toReal_sub_of_le (by exact_mod_cast (tsub_le_self : 1 - (1 / 2 : ℝ≥0) ≤ 1))
        ENNReal.one_ne_top]
      norm_num
  have hC₁_ne : ∀ x y : Bool, C₁ x y ≠ 0 := fun x y h0 ↦ by
    have hr := congrArg ENNReal.toReal h0
    rw [hC₁_val x y, ENNReal.toReal_zero] at hr; norm_num at hr
  have hC₂_tt : (C₂ true true).toReal = 3 / 4 := by
    simp only [C₂, bscChannel, bernPMF, PMF.ofFintype_apply, ↓reduceIte, ENNReal.coe_sub,
      ENNReal.coe_one]
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast h14) ENNReal.one_ne_top]; norm_num
  have hne : C₁ ≠ C₂ := fun h ↦ by
    have hval := congrArg (fun C : Bool → PMF Bool ↦ (C true true).toReal) h
    rw [hC₁_val true true, hC₂_tt] at hval; norm_num at hval
  let Θ : Set (Bool → PMF Bool) := {C₁}; let Φ : Set (Bool → PMF Bool) := {C₁, C₂}
  have hsub : Θ ⊆ Φ := by intro C hC; simp only [Θ, Set.mem_singleton_iff] at hC; simp [Φ, hC]
  have hssub : Θ ⊂ Φ := ⟨hsub, fun h ↦ hne (Set.mem_singleton_iff.mp (h (by simp [Φ]))).symm⟩
  have hdiv_eq : supCondSetDiv PX C₂ Θ = supCondKLDivChannel PX C₂ C₁ := by
    simp [supCondSetDiv_def, Θ]
  have hdiv_ne_top : supCondSetDiv PX C₂ Θ ≠ ∞ := by
    rw [hdiv_eq, supCondKLDivChannel_def]
    let _ : MeasurableSpace (Bool × Bool) := ⊤
    have _ : MeasurableSingletonClass (Bool × Bool) := ⟨fun _ ↦ trivial⟩
    exact (klDiv_eq_ofReal_sum_of_ac (PX.bind fun x ↦ (C₂ x).map (x, ·)).toMeasure
      (PX.bind fun x ↦ (C₁ x).map (x, ·)).toMeasure fun ⟨a, b⟩ h0 ↦ by
        exfalso
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          pmf_bind_map_eq_single PX C₁ Prod.mk (fun _ _ h ↦ Prod.ext_iff.mp h) rfl] at h0
        exact mul_ne_zero (hbern_ne a) (hC₁_ne a b) h0).1 ▸ ENNReal.ofReal_ne_top
  have hdiv_pos : 0 < supCondSetDiv PX C₂ Θ := by
    rw [hdiv_eq, supCondKLDivChannel_def, pos_iff_ne_zero]; intro h0
    have heq := (@klDiv_eq_zero_iff (Bool × Bool) ⊤ _ _ _ _).mp h0
    have hsing := congrArg (fun μ : @Measure (Bool × Bool) ⊤ ↦ (μ {(true, true)}).toReal) heq
    rw [@PMF.toMeasure_apply_singleton _ ⊤ _ _ trivial,
      @PMF.toMeasure_apply_singleton _ ⊤ _ _ trivial,
      pmf_bind_map_eq_single PX C₂ Prod.mk (fun _ _ h ↦ Prod.ext_iff.mp h) rfl,
      pmf_bind_map_eq_single PX C₁ Prod.mk (fun _ _ h ↦ Prod.ext_iff.mp h) rfl,
      ENNReal.toReal_mul, ENNReal.toReal_mul, hC₂_tt, hC₁_val true true, hhalf true] at hsing
    norm_num at hsing
  exact ⟨PX, Θ, Φ, hbern_ne, hPX_ne1, ⟨C₁, rfl⟩, hssub, C₂, by simp [Φ],
    hdiv_pos, hdiv_ne_top, thmSupervised_minmax_regret (by decide : 1 ≤ 2) PX ⟨C₁, rfl⟩ hsub⟩

end NonVacuity

end Papers.arxiv_2405_07252
