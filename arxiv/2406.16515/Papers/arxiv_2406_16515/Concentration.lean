module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.Algorithm
public import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Bounds for the Repaired Core Estimator (Claims 1–2, Repaired Lemmas 8 & 9)

Proves the accuracy and sample-size concentration bounds for the repaired layer-partitioned core
algorithm (`layeredTableLaw` and `layeredRun` from `Algorithm.lean`) under sharp parameters:

* **Claim 1 (`main.tex:594-611`)**: deterministic propagation of `Δ(q) = [(1-κ)/|mod(q)|,
  (1+κ)/|mod(q)|]` across decision nodes (`claim_decision_deltaInterval`,
  `goodTableUpTo_updateOddTable`).
* **Claim 2 (`claim:hat_rho`, `main.tex:681-686`)**: clamping `p(q) = min(ρ, m⁻¹)` preserves
  `Δ(q)` whenever `m ∈ ∇(q)` (`claim_hat_rho`).
* **Variance & Median-of-Means (`main.tex:705-759`, repaired with exact `2n` layers and exact
  `n_s` threshold)**: `Var[|𝔖̂_h(q)|] ≤ μ + 2n μ² / (1 - κ)` (`var_card_rpOrHat_le`), single-batch
  Chebyshev failure `≤ 1/4` (`prob_batchMean_not_nablaInterval_le`), and Hoeffding median-of-means
  amplification `≤ 1 / (16 |B|)` via `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`
  (`prob_median_not_nablaInterval_le`).
* **Repaired Lemma 8 (`lemma:proba_p(q)`)**: `Pr[¬ GoodTable κ h] ≤ 1/16` (`repaired_lemma8`).
* **Repaired Lemma 9 (`lemma:proba_S(q)`)**: `Pr[overflow ∧ GoodTable] ≤ 1/16`, `Pr[overflow] ≤
  1/8`, and `Pr[overflow ∨ ¬ GoodTable] ≤ 1/8` (`repaired_lemma9_good_and_overflow`,
  `repaired_lemma9`, `repaired_lemma9_bad_or_overflow`).

## Main definitions

* `Papers.arxiv_2406_16515.NormalNFBDD.deltaInterval`
* `Papers.arxiv_2406_16515.NormalNFBDD.nablaInterval`
* `Papers.arxiv_2406_16515.NormalNFBDD.GoodTableUpTo`
* `Papers.arxiv_2406_16515.NormalNFBDD.GoodTable`

## Main results

* `Papers.arxiv_2406_16515.NormalNFBDD.claim_decision_deltaInterval`
* `Papers.arxiv_2406_16515.NormalNFBDD.claim_hat_rho`
* `Papers.arxiv_2406_16515.NormalNFBDD.var_card_rpOrHat_le`
* `Papers.arxiv_2406_16515.NormalNFBDD.prob_batchMean_not_nablaInterval_le`
* `Papers.arxiv_2406_16515.NormalNFBDD.prob_median_not_nablaInterval_le`
* `Papers.arxiv_2406_16515.NormalNFBDD.repaired_lemma8`
* `Papers.arxiv_2406_16515.NormalNFBDD.repaired_lemma9`
-/

public section

namespace Papers.arxiv_2406_16515

open Finset
open scoped unitInterval ENNReal

namespace NormalNFBDD

variable {n : ℕ}

/-! ### Target accuracy intervals `Δ(q)`, `∇(q)`, and `GoodTableUpTo` -/

/-- Target probability interval `Δ(q) = [(1 - κ) / |mod(q)|, (1 + κ) / |mod(q)|]`
(Section 6.1, `main.tex:574-576`). -/
@[expose]
def deltaInterval (B : NormalNFBDD n) (κ : ℝ) (q : Fin B.numNodes) (x : ℝ) : Prop :=
  (1 - κ) / ((B.mods q).card : ℝ) ≤ x ∧ x ≤ (1 + κ) / ((B.mods q).card : ℝ)

/-- Target count interval `∇(q) = [|mod(q)| / (1 + κ), |mod(q)| / (1 - κ)]`
(Section 6.1, `main.tex:574-576`). -/
@[expose]
def nablaInterval (B : NormalNFBDD n) (κ : ℝ) (q : Fin B.numNodes) (x : ℝ) : Prop :=
  ((B.mods q).card : ℝ) / (1 + κ) ≤ x ∧ x ≤ ((B.mods q).card : ℝ) / (1 - κ)

/-- Table `h` lies in `Δ(q)` at every non-`0`-sink node `q` in layers `≤ L`. -/
@[expose]
def GoodTableUpTo (B : NormalNFBDD n) (κ : ℝ) (L : ℕ) (h : Fin B.numNodes → ℚ) : Prop :=
  ∀ q, q ≠ B.zeroSink → B.layer q ≤ L → B.deltaInterval κ q (h q)

/-- Table `h` lies in `Δ(q)` at every non-`0`-sink node of `B`. -/
@[expose]
def GoodTable (B : NormalNFBDD n) (κ : ℝ) (h : Fin B.numNodes → ℚ) : Prop :=
  B.GoodTableUpTo κ (2 * n) h

/-- Monotonicity of `GoodTableUpTo` in the layer bound. -/
theorem GoodTableUpTo.mono {B : NormalNFBDD n} {κ : ℝ} {L₁ L₂ : ℕ} {h : Fin B.numNodes → ℚ}
    (hG : B.GoodTableUpTo κ L₂ h) (hle : L₁ ≤ L₂) : B.GoodTableUpTo κ L₁ h :=
  fun q hq hl => hG q hq (hl.trans hle)

/-- Congruence of `GoodTableUpTo` when two tables agree on layers `≤ L`. -/
theorem GoodTableUpTo.congr {B : NormalNFBDD n} {κ : ℝ} {L : ℕ} {h₁ h₂ : Fin B.numNodes → ℚ}
    (heq : ∀ q, B.layer q ≤ L → h₁ q = h₂ q) (hG : B.GoodTableUpTo κ L h₁) :
    B.GoodTableUpTo κ L h₂ :=
  fun q hq hl => heq q hl ▸ hG q hq hl

/-- `initTable` is good at layer `0` for every `κ ≥ 0`. -/
theorem goodTableUpTo_initTable (B : NormalNFBDD n) {κ : ℝ} (hκ : 0 ≤ κ) :
    B.GoodTableUpTo κ 0 B.initTable := by
  intro q hq0 hl
  have hl0 : B.layer q = 0 := Nat.eq_zero_of_le_zero hl
  rcases (B.layer_eq_zero_iff q).mp hl0 with rfl | rfl
  · exact absurd rfl hq0
  · simp only [deltaInterval, B.mods_oneSink, Finset.card_singleton, Nat.cast_one, div_one,
      B.initTable_eq_one, Rat.cast_one]
    exact ⟨by linarith, by linarith⟩

/-- Reciprocal correspondence: `x ∈ ∇(q)` implies `0 < x` and `x⁻¹ ∈ Δ(q)`. -/
theorem inv_mem_deltaInterval_of_nablaInterval (B : NormalNFBDD n) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) {q : Fin B.numNodes} (hq0 : q ≠ B.zeroSink) {x : ℝ}
    (hx : B.nablaInterval κ q x) :
    0 < x ∧ B.deltaInterval κ q x⁻¹ := by
  have hM : (0 : ℝ) < (B.mods q).card := Nat.cast_pos.mpr (B.card_mods_pos hq0)
  have h1m : 0 < 1 - κ := by linarith
  have h1p : 0 < 1 + κ := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hM h1p) hx.1
  refine ⟨hx_pos, ?_, ?_⟩
  · have h1 := (inv_le_inv₀ (div_pos hM h1m) hx_pos).mpr hx.2
    rwa [inv_div] at h1
  · have h2 := (inv_le_inv₀ hx_pos (div_pos hM h1p)).mpr hx.1
    rwa [inv_div] at h2

/-- **Claim 1 (`main.tex:594-611`)**: whenever `h(1-sink) = 1` and `κ ≥ 0`, some non-`0`-sink
node fails `Δ(q)` if and only if some positive-layer node `q` fails `Δ(q)` while all of its
non-`0`-sink descendants lie in `Δ`. -/
theorem claim_bad_event_iff_minimal (B : NormalNFBDD n) {κ : ℝ} (hκ : 0 ≤ κ)
    {h : Fin B.numNodes → ℚ} (h1 : h B.oneSink = 1) :
    (∃ q, q ≠ B.zeroSink ∧ ¬ B.deltaInterval κ q (h q)) ↔
      ∃ q, 0 < B.layer q ∧ ¬ B.deltaInterval κ q (h q) ∧
        ∀ q' ∈ B.descendants q, q' ≠ B.zeroSink → B.deltaInterval κ q' (h q') := by
  classical
  constructor
  · rintro ⟨q0, hq0, hbad0⟩
    set S : Finset (Fin B.numNodes) :=
      Finset.univ.filter fun q => q ≠ B.zeroSink ∧ ¬ B.deltaInterval κ q (h q)
    have hne : S.Nonempty := ⟨q0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0, hbad0⟩⟩
    obtain ⟨q, hqS, hmin⟩ := Finset.exists_min_image S Fin.val hne
    obtain ⟨hq_ne0, hq_bad⟩ := (Finset.mem_filter.mp hqS).2
    have hq_pos : 0 < B.layer q := by
      by_contra hle
      have hl0 : B.layer q = 0 := by omega
      rcases (B.layer_eq_zero_iff q).mp hl0 with rfl | rfl
      · exact hq_ne0 rfl
      · apply hq_bad
        simp only [deltaInterval, B.mods_oneSink, Finset.card_singleton, Nat.cast_one, div_one,
          h1, Rat.cast_one]
        exact ⟨by linarith, by linarith⟩
    refine ⟨q, hq_pos, hq_bad, fun q' hdesc hq'0 => ?_⟩
    by_contra hq'bad
    have hlt := B.lt_of_mem_descendants hdesc
    have hle := hmin q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'0, hq'bad⟩)
    omega
  · rintro ⟨q, hpos, hbad, _⟩
    have hne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.layer_zeroSink] at hpos; omega
    exact ⟨q, hne0, hbad⟩

/-! ### Decision-node propagation (`main.tex:636`, `P(q) = 0`) -/

/-- **Decision-node propagation (`main.tex:636`)**: if both non-`0`-sink children of a decision node
`q = ite(x, q₁, q₀)` lie in `Δ`, then `decProb h q₁ q₀ ∈ Δ(q)`. -/
theorem claim_decision_deltaInterval (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {k : ℕ} {h : Fin B.numNodes → ℚ} (hV : B.ValidTableUpTo (2 * k) h)
    (hG : B.GoodTableUpTo κ (2 * k) h) {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) (hl : B.layer q = 2 * k + 1) :
    B.deltaInterval κ q (B.decProb h q1 q0 : ℝ) := by
  have h1m : 0 < 1 - κ := by linarith
  have h1p : 0 < 1 + κ := by linarith
  have hne := B.isZeroReduced.1 q x q1 q0 hk
  have hcard := B.card_mods_decision hk
  by_cases h1 : q1 = B.zeroSink
  · have h0 : q0 ≠ B.zeroSink := fun h0 => hne ⟨h1, h0⟩
    rw [B.decProb_eq_right_of_zeroSink h h1]
    have hl0 : B.layer q0 = 2 * k := by
      have := B.layer_child_of_decision hk (Or.inr rfl) h0; omega
    have hmod_eq : (B.mods q).card = (B.mods q0).card := by
      rw [hcard, h1, B.mods_zeroSink, Finset.card_empty, zero_add]
    have hg0 := hG q0 h0 (le_of_eq hl0)
    rwa [deltaInterval, hmod_eq]
  · by_cases h0 : q0 = B.zeroSink
    · rw [B.decProb_eq_left_of_zeroSink h h1 h0]
      have hl1 : B.layer q1 = 2 * k := by
        have := B.layer_child_of_decision hk (Or.inl rfl) h1; omega
      have hmod_eq : (B.mods q).card = (B.mods q1).card := by
        rw [hcard, h0, B.mods_zeroSink, Finset.card_empty, add_zero]
      have hg1 := hG q1 h1 (le_of_eq hl1)
      rwa [deltaInterval, hmod_eq]
    · rw [B.decProb_of_ne_zeroSink h h1 h0]
      have hl1 : B.layer q1 = 2 * k := by
        have := B.layer_child_of_decision hk (Or.inl rfl) h1; omega
      have hl0 : B.layer q0 = 2 * k := by
        have := B.layer_child_of_decision hk (Or.inr rfl) h0; omega
      have hM1 : (0 : ℝ) < (B.mods q1).card := Nat.cast_pos.mpr (B.card_mods_pos h1)
      have hM0 : (0 : ℝ) < (B.mods q0).card := Nat.cast_pos.mpr (B.card_mods_pos h0)
      have hM : ((B.mods q).card : ℝ) = ((B.mods q1).card : ℝ) + ((B.mods q0).card : ℝ) := by
        exact_mod_cast hcard
      have hh1_pos : (0 : ℝ) < (h q1 : ℝ) := by
        exact_mod_cast (hV.2.1 q1 h1 (le_of_eq hl1)).1
      have hh0_pos : (0 : ℝ) < (h q0 : ℝ) := by
        exact_mod_cast (hV.2.1 q0 h0 (le_of_eq hl0)).1
      obtain ⟨h1lo, h1hi⟩ := hG q1 h1 (le_of_eq hl1)
      obtain ⟨h0lo, h0hi⟩ := hG q0 h0 (le_of_eq hl0)
      have hi1_lo : ((B.mods q1).card : ℝ) / (1 + κ) ≤ (h q1 : ℝ)⁻¹ := by
        have := (inv_le_inv₀ (div_pos h1p hM1) hh1_pos).mpr h1hi
        rwa [inv_div] at this
      have hi1_hi : (h q1 : ℝ)⁻¹ ≤ ((B.mods q1).card : ℝ) / (1 - κ) := by
        have := (inv_le_inv₀ hh1_pos (div_pos h1m hM1)).mpr h1lo
        rwa [inv_div] at this
      have hi0_lo : ((B.mods q0).card : ℝ) / (1 + κ) ≤ (h q0 : ℝ)⁻¹ := by
        have := (inv_le_inv₀ (div_pos h1p hM0) hh0_pos).mpr h0hi
        rwa [inv_div] at this
      have hi0_hi : (h q0 : ℝ)⁻¹ ≤ ((B.mods q0).card : ℝ) / (1 - κ) := by
        have := (inv_le_inv₀ hh0_pos (div_pos h1m hM0)).mpr h0lo
        rwa [inv_div] at this
      have hsum_lo : ((B.mods q).card : ℝ) / (1 + κ) ≤ (h q1 : ℝ)⁻¹ + (h q0 : ℝ)⁻¹ := by
        rw [hM, add_div]; linarith
      have hsum_hi : (h q1 : ℝ)⁻¹ + (h q0 : ℝ)⁻¹ ≤ ((B.mods q).card : ℝ) / (1 - κ) := by
        rw [hM, add_div]; linarith
      have hcast : (((1 / h q1 + 1 / h q0)⁻¹ : ℚ) : ℝ) = ((h q1 : ℝ)⁻¹ + (h q0 : ℝ)⁻¹)⁻¹ := by
        push_cast; simp [one_div]
      rw [hcast]
      have hq_ne0 : q ≠ B.zeroSink := fun hz => by rw [hz, B.kind_zeroSink] at hk; cases hk
      exact (B.inv_mem_deltaInterval_of_nablaInterval hκ0 hκ1 hq_ne0 ⟨hsum_lo, hsum_hi⟩).2

/-- Deterministic odd-layer preservation: `GoodTableUpTo κ (2k)` implies
`GoodTableUpTo κ (2k + 1)` after `updateOddTable k` (`P(q) = 0` for decision nodes,
`main.tex:636`). -/
theorem goodTableUpTo_updateOddTable (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {k : ℕ} {h : Fin B.numNodes → ℚ} (hV : B.ValidTableUpTo (2 * k) h)
    (hG : B.GoodTableUpTo κ (2 * k) h) :
    B.GoodTableUpTo κ (2 * k + 1) (B.updateOddTable k h) := by
  intro q hq0 hl
  by_cases htop : B.layer q = 2 * k + 1
  · have hdec : (B.kind q).isDecision = true := B.isDecision_of_layer_odd (by omega)
    cases hk : B.kind q with
    | sink0 => simp [hk] at hdec
    | sink1 => simp [hk] at hdec
    | orNode _ => simp [hk] at hdec
    | decision x q1 q0 =>
      rw [B.updateOddTable_decision k h htop hk]
      exact B.claim_decision_deltaInterval hκ0 hκ1 hV hG hk htop
  · have hle : B.layer q ≤ 2 * k := by omega
    rw [B.updateOddTable_eq_of_layer_le k h hle]
    exact hG q hq0 hle

/-! ### Claim 2: clamping `p(q) = min(ρ, m⁻¹)` preserves `Δ(q)` (`main.tex:681-686`) -/

/-- Under `GoodTableUpTo κ (2k + 1) h`, every `∨`-node `q` at layer `2k + 2` satisfies
`(1 - κ) / |mod(q)| ≤ minChildProb h cs`. -/
theorem minChildProb_ge_of_good (B : NormalNFBDD n) {κ : ℝ} (hκ1 : κ < 1) {k : ℕ}
    {h : Fin B.numNodes → ℚ} (hG : B.GoodTableUpTo κ (2 * k + 1) h)
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs) :
    (1 - κ) / ((B.mods q).card : ℝ) ≤ (B.minChildProb h cs : ℝ) := by
  obtain ⟨hne, hno0⟩ := B.isZeroReduced.2 q cs hk
  obtain ⟨c, hc, hEq⟩ := B.exists_mem_minChildProb h hne
  have hc0 : c ≠ B.zeroSink := fun h0 => hno0 (h0 ▸ hc)
  have hlc : B.layer c = 2 * k + 1 := by
    have := B.layer_child_of_orNode hk hc; omega
  have hMc_pos : (0 : ℝ) < (B.mods c).card := Nat.cast_pos.mpr (B.card_mods_pos hc0)
  have hMc_le : ((B.mods c).card : ℝ) ≤ ((B.mods q).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (B.mods_subset_of_orNode hk hc))
  have h1m : 0 ≤ 1 - κ := by linarith
  calc (1 - κ) / ((B.mods q).card : ℝ)
      ≤ (1 - κ) / ((B.mods c).card : ℝ) := div_le_div_of_nonneg_left h1m hMc_pos hMc_le
    _ ≤ (h c : ℝ) := (hG c hc0 (le_of_eq hlc)).1
    _ = (B.minChildProb h cs : ℝ) := by rw [hEq]

/-- **Claim 2 (`claim:hat_rho`, `main.tex:681-686`)**: under `GoodTableUpTo κ (2k + 1) h`, if the
batch median `m` lies in `∇(q)`, then `estOrProb = min(ρ, m⁻¹)` lies in `Δ(q)`. -/
theorem claim_hat_rho (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {k n_t n_s : ℕ}
    {h : Fin B.numNodes → ℚ} (hG : B.GoodTableUpTo κ (2 * k + 1) h)
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs)
    (hats : Fin n_t × Fin n_s → Finset (PartialAssign n))
    (hmed : B.nablaInterval κ q
      (medianRat (fun j : Fin n_t => batchMean n_s (B.minChildProb h cs) (fun s => hats (j, s))) :
        ℝ)) :
    B.deltaInterval κ q (estOrProb n_t n_s (B.minChildProb h cs) hats : ℝ) := by
  have hq0 : q ≠ B.zeroSink := fun hz => by rw [hz, B.kind_zeroSink] at hk; cases hk
  obtain ⟨hm_posR, hinv_lo, hinv_hi⟩ :=
    B.inv_mem_deltaInterval_of_nablaInterval hκ0 hκ1 hq0 hmed
  have hm_pos : 0 < medianRat (fun j : Fin n_t =>
      batchMean n_s (B.minChildProb h cs) (fun s => hats (j, s))) := by
    exact_mod_cast hm_posR
  rw [estOrProb_eq_min_of_pos n_t n_s (B.minChildProb h cs) hats hm_pos, Rat.cast_min, Rat.cast_inv]
  have hρ_lo := B.minChildProb_ge_of_good hκ1 hG hl hk
  exact ⟨le_min hρ_lo hinv_lo, (min_le_right _ _).trans hinv_hi⟩

/-! ### Variance upper bound (`main.tex:705-730`, exact `2n` layer count) -/

/-- Second moment of a `Finset` cardinality as diagonal plus off-diagonal indicator pairs. -/
private theorem card_sq_eq_sum_diag_add_offdiag {α : Type*} [DecidableEq α]
    {S M : Finset α} (hsub : S ⊆ M) :
    ((S.card : ℝ) ^ 2) =
      (S.card : ℝ) +
      ∑ α ∈ M, ∑ α' ∈ M.erase α, if α ∈ S ∧ α' ∈ S then (1 : ℝ) else 0 := by
  have hcard : (S.card : ℝ) = ∑ α ∈ M, if α ∈ S then (1 : ℝ) else 0 := by
    simp [Finset.inter_eq_right.mpr hsub]
  have hprod : (S.card : ℝ) ^ 2 =
      ∑ α ∈ M, ∑ α' ∈ M, if α ∈ S ∧ α' ∈ S then (1 : ℝ) else 0 := by
    rw [sq, hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    by_cases h1 : α ∈ S <;> by_cases h2 : α' ∈ S <;> simp [h1, h2]
  rw [hprod, hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← Finset.add_sum_erase M _ hα]
  simp only [and_self]

/-- **Repaired Variance Upper Bound (`main.tex:705-730`)**: for a `∨`-node `q` at layer `2k + 2`
under `ValidTableUpTo (2k + 1)` and `GoodTableUpTo κ (2k + 1)`, letting `μ = ρ * |mod(q)|`:
`Var[|𝔖̂_h(q)|] ≤ μ + 2n μ² / (1 - κ)`. -/
theorem var_card_rpOrHat_le (B : NormalNFBDD n) {κ : ℝ} (hκ1 : κ < 1) {k : ℕ}
    {h : Fin B.numNodes → ℚ} (hV : B.ValidTableUpTo (2 * k + 1) h)
    (hG : B.GoodTableUpTo κ (2 * k + 1) h) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs) :
    let μ : ℝ := (B.minChildProb h cs : ℝ) * ((B.mods q).card : ℝ)
    pmfVar (B.rpOrHat h k) (fun st => ((st q).card : ℝ)) ≤
      μ + 2 * (n : ℝ) * μ ^ 2 / (1 - κ) := by
  intro μ
  have h1m : 0 < 1 - κ := by linarith
  have hρ_pos : (0 : ℝ) < (B.minChildProb h cs : ℝ) := by
    exact_mod_cast B.minChildProb_pos_of_valid hV hk (by omega)
  refine (pmfVar_le_expect_sq (B.rpOrHat h k) (fun st => ((st q).card : ℝ))).trans ?_
  have hexp_sq :
      pmfExpect (B.rpOrHat h k) (fun st => ((st q).card : ℝ) ^ 2) =
      μ + ∑ α ∈ B.mods q, ∑ α' ∈ (B.mods q).erase α,
        ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal := by
    have hsplit : pmfExpect (B.rpOrHat h k) (fun st => ((st q).card : ℝ) ^ 2) =
        pmfExpect (B.rpOrHat h k) (fun st => ((st q).card : ℝ)) +
        pmfExpect (B.rpOrHat h k) (fun st =>
          ∑ α ∈ B.mods q, ∑ α' ∈ (B.mods q).erase α,
            if α ∈ st q ∧ α' ∈ st q then (1 : ℝ) else 0) := by
      rw [← pmfExpect_add]
      exact pmfExpect_congr_support _ fun st hst =>
        card_sq_eq_sum_diag_add_offdiag (B.rpOrHat_support_subset h k hst q)
    rw [hsplit, B.expect_card_rpOrHat hV hl hk, pmfExpect_sum_finset]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pmfExpect_sum_finset]
    refine Finset.sum_congr rfl fun α' _ => ?_
    exact pmfExpect_indicator (B.rpOrHat h k) (fun st => α ∈ st q ∧ α' ∈ st q)
  rw [hexp_sq]
  refine add_le_add le_rfl ?_
  have hα_bound : ∀ α ∈ B.mods q,
      ∑ α' ∈ (B.mods q).erase α,
        ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal ≤
      2 * (n : ℝ) * ((B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ)) := by
    intro α hα
    have hspec := B.derivationPath_spec q hα
    have hpair_le : ∑ α' ∈ (B.mods q).erase α,
        ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal ≤
        ∑ α' ∈ (B.mods q).erase α,
          (B.minChildProb h cs : ℝ) ^ 2 /
            (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) := by
      refine Finset.sum_le_sum fun α' hα' => ?_
      obtain ⟨hne, hα'm⟩ := Finset.mem_erase.mp hα'
      have h6 := B.prob_mem_both_rpOrHat_le hV hl hl hk hk hα hα'm (fun hEq => hne hEq.2.symm)
      simpa [sq] using h6
    have hfiber : ∑ α' ∈ (B.mods q).erase α,
        (B.minChildProb h cs : ℝ) ^ 2 /
          (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) =
        ∑ ℓ ∈ Finset.range (B.layer q),
          ∑ α' ∈ ((B.mods q).erase α).filter
            (fun α' => DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ),
            (B.minChildProb h cs : ℝ) ^ 2 /
              (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun α' hα' => by
        obtain ⟨hne, hα'm⟩ := Finset.mem_erase.mp hα'
        exact Finset.mem_range.mpr (B.lcpnIdx_lt_layer_of_ne hα hα'm hne.symm)) _
    have hlayer_le : ∀ ℓ ∈ Finset.range (B.layer q),
        ∑ α' ∈ ((B.mods q).erase α).filter
          (fun α' => DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ),
          (B.minChildProb h cs : ℝ) ^ 2 /
            (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) ≤
        (B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ) := by
      intro ℓ hℓmem
      have hℓ : ℓ < B.layer q := Finset.mem_range.mp hℓmem
      have hℓle : ℓ ≤ B.layer q := le_of_lt hℓ
      set qℓ := (B.derivationPath q α).verts[ℓ]'(hspec.2.2.2 ℓ hℓle).choose
      have hqℓ_layer : B.layer qℓ = ℓ := (hspec.2.2.2 ℓ hℓle).choose_spec.1
      have hqℓ_ne0 : qℓ ≠ B.zeroSink := (hspec.2.2.2 ℓ hℓle).choose_spec.2.1
      have hconst : ∀ α' ∈ ((B.mods q).erase α).filter
          (fun α' => DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ),
          DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α') = qℓ := by
        intro α' hα'
        obtain ⟨_, hidx⟩ := Finset.mem_filter.mp hα'
        exact (B.lcpn_eq_iff_lcpnIdx_eq hα hℓle).mpr hidx
      have hsum_const : ∑ α' ∈ ((B.mods q).erase α).filter
          (fun α' => DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ),
          (B.minChildProb h cs : ℝ) ^ 2 /
            (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) =
          ((((B.mods q).erase α).filter
            (fun α' => DerivPath.lcpnIdx (B.derivationPath q α)
              (B.derivationPath q α') = ℓ)).card : ℝ) *
            ((B.minChildProb h cs : ℝ) ^ 2 / (h qℓ : ℝ)) := by
        rw [Finset.sum_congr rfl fun α' hα' => by rw [hconst α' hα'],
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum_const]
      have hsub_div : ((B.mods q).erase α).filter
          (fun α' => DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ) ⊆
          B.divergeSet q α ℓ := by
        intro α' hα'
        obtain ⟨hmem, hidx⟩ := Finset.mem_filter.mp hα'
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmem).2, hidx⟩
      have hcard_le : ((((B.mods q).erase α).filter
          (fun α' => DerivPath.lcpnIdx (B.derivationPath q α)
            (B.derivationPath q α') = ℓ)).card : ℝ) ≤
          ((B.mods q).card : ℝ) / ((B.mods qℓ).card : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_div)).trans
          (B.card_divergeSet_le_div hα ℓ hℓle)
      have hqℓ_pos : (0 : ℝ) < (h qℓ : ℝ) := by
        exact_mod_cast (hV.2.1 qℓ hqℓ_ne0 (by omega)).1
      have hMℓ_pos : (0 : ℝ) < (B.mods qℓ).card := Nat.cast_pos.mpr (B.card_mods_pos hqℓ_ne0)
      have hqℓ_good : (1 - κ) / ((B.mods qℓ).card : ℝ) ≤ (h qℓ : ℝ) :=
        (hG qℓ hqℓ_ne0 (by omega)).1
      have hinv_le : (h qℓ : ℝ)⁻¹ ≤ ((B.mods qℓ).card : ℝ) / (1 - κ) := by
        have := (inv_le_inv₀ hqℓ_pos (div_pos h1m hMℓ_pos)).mpr hqℓ_good
        rwa [inv_div] at this
      calc ((((B.mods q).erase α).filter
              (fun α' => DerivPath.lcpnIdx (B.derivationPath q α)
                (B.derivationPath q α') = ℓ)).card : ℝ) *
            ((B.minChildProb h cs : ℝ) ^ 2 / (h qℓ : ℝ))
          ≤ (((B.mods q).card : ℝ) / ((B.mods qℓ).card : ℝ)) *
              ((B.minChildProb h cs : ℝ) ^ 2 / (h qℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ((B.mods q).card : ℝ) / ((B.mods qℓ).card : ℝ) *
              ((B.minChildProb h cs : ℝ) ^ 2 * (h qℓ : ℝ)⁻¹) := by ring
        _ ≤ ((B.mods q).card : ℝ) / ((B.mods qℓ).card : ℝ) *
              ((B.minChildProb h cs : ℝ) ^ 2 * (((B.mods qℓ).card : ℝ) / (1 - κ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
        _ = (B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ) := by
            field_simp [hMℓ_pos.ne', h1m.ne']
    have hsum_range : ∑ ℓ ∈ Finset.range (B.layer q),
        (B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ) ≤
        2 * (n : ℝ) * ((B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hle2n : (B.layer q : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast B.layer_le_two_mul_n q
      exact mul_le_mul_of_nonneg_right hle2n (by positivity)
    exact hpair_le.trans ((hfiber ▸ Finset.sum_le_sum hlayer_le).trans hsum_range)
  calc ∑ α ∈ B.mods q, ∑ α' ∈ (B.mods q).erase α,
        ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal
      ≤ ∑ _α ∈ B.mods q,
          2 * (n : ℝ) * ((B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ)) :=
        Finset.sum_le_sum hα_bound
    _ = ((B.mods q).card : ℝ) *
          (2 * (n : ℝ) * ((B.minChildProb h cs : ℝ) ^ 2 * ((B.mods q).card : ℝ) / (1 - κ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (n : ℝ) * μ ^ 2 / (1 - κ) := by dsimp only [μ]; ring

/-! ### Single-batch Chebyshev and Hoeffding median-of-means bounds (`main.tex:734-759`) -/

/-- **Single-batch Chebyshev bound**: for `n_s ≥ 4 (2n + 1) (1 + κ)² / (κ² (1 - κ))`, a single
batch mean `M_j` falls outside `∇(q)` with probability at most `1 / 4`. -/
theorem prob_batchMean_not_nablaInterval_le (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < 1) {k n_s : ℕ} {h : Fin B.numNodes → ℚ} (hV : B.ValidTableUpTo (2 * k + 1) h)
    (hG : B.GoodTableUpTo κ (2 * k + 1) h) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs)
    (hns : 4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ)) :
    ((Cslib.Probability.PMF.pi fun _ : Fin n_s => B.rpOrHat h k).toOuterMeasure
      {batch | ¬ B.nablaInterval κ q
        (batchMean n_s (B.minChildProb h cs) (fun s => batch s q) : ℝ)}).toReal ≤ 1 / 4 := by
  have h1m : 0 < 1 - κ := by linarith
  have h1p : 0 < 1 + κ := by linarith
  have hns_posR : (0 : ℝ) < (n_s : ℝ) := lt_of_lt_of_le (by positivity) hns
  have hq0 : q ≠ B.zeroSink := fun hz => by rw [hz, B.kind_zeroSink] at hk; cases hk
  have hM_pos : (0 : ℝ) < (B.mods q).card := Nat.cast_pos.mpr (B.card_mods_pos hq0)
  have hρ_pos : (0 : ℝ) < (B.minChildProb h cs : ℝ) := by
    exact_mod_cast B.minChildProb_pos_of_valid hV hk (by omega)
  set P := Cslib.Probability.PMF.pi fun _ : Fin n_s => B.rpOrHat h k
  set f : (Fin n_s → SampleState B) → ℝ := fun batch =>
    (batchMean n_s (B.minChildProb h cs) (fun s => batch s q) : ℝ)
  set c : ℝ := ((B.minChildProb h cs : ℝ) * (n_s : ℝ))⁻¹
  have hf_eq : f = fun batch => c * ∑ s : Fin n_s, ((batch s q).card : ℝ) := by
    funext batch
    exact batchMean_cast_eq n_s (B.minChildProb h cs) (fun s => batch s q)
  have hexp : pmfExpect P f = ((B.mods q).card : ℝ) := by
    rw [hf_eq, pmfExpect_const_mul]
    dsimp only [P]
    rw [pmfExpect_pi_sum (f := fun (_ : Fin n_s) (st : SampleState B) => ((st q).card : ℝ))]
    simp_rw [B.expect_card_rpOrHat hV hl hk, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c]
    field_simp [hρ_pos.ne', hns_posR.ne']
  set μ : ℝ := (B.minChildProb h cs : ℝ) * ((B.mods q).card : ℝ)
  have hμ_ge : 1 - κ ≤ μ := by
    have hρ_ge := B.minChildProb_ge_of_good hκ1 hG hl hk
    have := mul_le_mul_of_nonneg_right hρ_ge hM_pos.le
    rwa [div_mul_cancel₀ _ hM_pos.ne'] at this
  have hμ_pos : 0 < μ := lt_of_lt_of_le h1m hμ_ge
  have hvar : pmfVar P f ≤
      ((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * ((2 * (n : ℝ) + 1) / (1 - κ)) := by
    rw [hf_eq, pmfVar_const_mul]
    dsimp only [P]
    rw [pmfVar_pi_sum (f := fun (_ : Fin n_s) (st : SampleState B) => ((st q).card : ℝ))]
    have hsum_var : ∑ _s : Fin n_s, pmfVar (B.rpOrHat h k) (fun st => ((st q).card : ℝ)) ≤
        (n_s : ℝ) * (μ + 2 * (n : ℝ) * μ ^ 2 / (1 - κ)) := by
      calc ∑ _s : Fin n_s, pmfVar (B.rpOrHat h k) (fun st => ((st q).card : ℝ))
          ≤ ∑ _s : Fin n_s, (μ + 2 * (n : ℝ) * μ ^ 2 / (1 - κ)) :=
            Finset.sum_le_sum fun _ _ => B.var_card_rpOrHat_le hκ1 hV hG hl hk
        _ = (n_s : ℝ) * (μ + 2 * (n : ℝ) * μ ^ 2 / (1 - κ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : c ^ 2 * ((n_s : ℝ) * (μ + 2 * (n : ℝ) * μ ^ 2 / (1 - κ))) =
        ((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * (μ⁻¹ + 2 * (n : ℝ) / (1 - κ)) := by
      dsimp only [c, μ]
      field_simp [hρ_pos.ne', hns_posR.ne', hM_pos.ne', h1m.ne']
    have hinv_μ : μ⁻¹ ≤ (1 - κ)⁻¹ := (inv_le_inv₀ hμ_pos h1m).mpr hμ_ge
    calc c ^ 2 * ∑ _s : Fin n_s, pmfVar (B.rpOrHat h k) (fun st => ((st q).card : ℝ))
        ≤ c ^ 2 * ((n_s : ℝ) * (μ + 2 * (n : ℝ) * μ ^ 2 / (1 - κ))) :=
          mul_le_mul_of_nonneg_left hsum_var (sq_nonneg c)
      _ = ((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * (μ⁻¹ + 2 * (n : ℝ) / (1 - κ)) := h1
      _ ≤ ((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * ((1 - κ)⁻¹ + 2 * (n : ℝ) / (1 - κ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hinv_μ le_rfl) (by positivity)
      _ = ((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * ((2 * (n : ℝ) + 1) / (1 - κ)) := by
          rw [← one_div, ← add_div, add_comm]
  set t : ℝ := κ * ((B.mods q).card : ℝ) / (1 + κ)
  have ht_pos : 0 < t := by positivity
  have hsub : ∀ batch ∈ P.support,
      batch ∈ {batch | ¬ B.nablaInterval κ q (f batch)} →
      batch ∈ {batch | t ≤ |f batch - pmfExpect P f|} := by
    intro batch _ hnot
    simp only [Set.mem_ofPred_eq] at hnot ⊢
    rw [hexp]
    by_contra hlt
    push Not at hlt
    have habs := abs_lt.mp hlt
    apply hnot
    refine ⟨?_, ?_⟩
    · have hlow : ((B.mods q).card : ℝ) / (1 + κ) = ((B.mods q).card : ℝ) - t := by
        dsimp only [t]; field_simp [h1p.ne']; ring
      linarith
    · have hdiff : t ≤ κ * ((B.mods q).card : ℝ) / (1 - κ) := by
        dsimp only [t]
        exact div_le_div_of_nonneg_left (by positivity) h1m (by linarith)
      have hhi : ((B.mods q).card : ℝ) / (1 - κ) =
          ((B.mods q).card : ℝ) + κ * ((B.mods q).card : ℝ) / (1 - κ) := by
        field_simp [h1m.ne']; ring
      linarith
  have hcheb := (toOuterMeasure_mono_support P hsub).trans (pmf_chebyshev P f ht_pos)
  have hfinal : pmfVar P f / t ^ 2 ≤ 1 / 4 := by
    have hnum : pmfVar P f / t ^ 2 ≤
        (((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * ((2 * (n : ℝ) + 1) / (1 - κ))) / t ^ 2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg t)
    have hsimp :
        (((B.mods q).card : ℝ) ^ 2 / (n_s : ℝ) * ((2 * (n : ℝ) + 1) / (1 - κ))) / t ^ 2 =
        (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / ((n_s : ℝ) * κ ^ 2 * (1 - κ)) := by
      dsimp only [t]
      field_simp [hM_pos.ne', hns_posR.ne', hκ0.ne', h1m.ne', h1p.ne']
    rw [hsimp] at hnum
    refine hnum.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hns' := (div_le_iff₀ (by positivity : (0 : ℝ) < κ ^ 2 * (1 - κ))).mp hns
    linarith
  exact hcheb.trans hfinal

/-- Product `PMF.pi` over `Fin n_t × Fin n_s` equals the nested `PMF.pi` pushed forward by
`Function.uncurry`. -/
private theorem pi_prod_eq_map_pi_pi {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    (p : PMF γ) :
    Cslib.Probability.PMF.pi (fun _ : α × β => p) =
      (Cslib.Probability.PMF.pi fun _ : α => Cslib.Probability.PMF.pi fun _ : β => p).map
        Function.uncurry := by
  ext f
  rw [PMF.map_apply, tsum_eq_single (Function.curry f)]
  · simp only [Function.uncurry_curry, ↓reduceIte, Cslib.Probability.PMF.pi_apply,
      Function.curry_apply]
    exact Fintype.prod_prod_type _
  · intro g hg
    have hne : f ≠ Function.uncurry g := fun h =>
      hg (by rw [h]; exact (Function.curry_uncurry g).symm)
    simp [hne]

/-- **Median-of-Means Hoeffding bound (`main.tex:750-759`)**: for `0 < n_t`,
`n_s ≥ 4 (2n + 1) (1 + κ)² / (κ² (1 - κ))`, and `n_t ≥ 8 ln(16 |B|)`, the median of `n_t`
independent batch means falls outside `∇(q)` with probability at most `1 / (16 |B|)`. -/
theorem prob_median_not_nablaInterval_le (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {k n_t n_s : ℕ} (hnt_pos : 0 < n_t) {h : Fin B.numNodes → ℚ}
    (hV : B.ValidTableUpTo (2 * k + 1) h)
    (hG : B.GoodTableUpTo κ (2 * k + 1) h) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs)
    (hns : 4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ)) :
    ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpOrHat h k).toOuterMeasure
      {hats | ¬ B.nablaInterval κ q
        (medianRat (fun j : Fin n_t =>
          batchMean n_s (B.minChildProb h cs) (fun s => hats (j, s) q)) : ℝ)}).toReal ≤
      1 / (16 * (B.size : ℝ)) := by
  classical
  set P_batch := Cslib.Probability.PMF.pi fun _ : Fin n_s => B.rpOrHat h k
  set P_grid := Cslib.Probability.PMF.pi fun _ : Fin n_t => P_batch
  rw [pi_prod_eq_map_pi_pi (B.rpOrHat h k), toOuterMeasure_map_apply_toReal]
  let isBad : (Fin n_s → SampleState B) → Prop := fun batch =>
    ¬ B.nablaInterval κ q (batchMean n_s (B.minChildProb h cs) (fun s => batch s q) : ℝ)
  let score : Fin n_t → (Fin n_s → SampleState B) → ℝ := fun _ batch =>
    if isBad batch then 1 else 0
  have hscore_icc : ∀ (j : Fin n_t) (b : Fin n_s → SampleState B),
      b ∈ P_batch.support → score j b ∈ Set.Icc (0 : ℝ) 1 := by
    intro j b _; dsimp only [score]; split_ifs <;> norm_num
  have hmean_each : ∀ j : Fin n_t,
      ∑ b : Fin n_s → SampleState B, (P_batch b).toReal * score j b ≤ 1 / 4 := by
    intro j
    have heq : ∑ b : Fin n_s → SampleState B, (P_batch b).toReal * score j b =
        (P_batch.toOuterMeasure {b | isBad b}).toReal :=
      (toOuterMeasure_pred_toReal P_batch isBad).symm
    rw [heq]
    exact B.prob_batchMean_not_nablaInterval_le hκ0 hκ1 hV hG hl hk hns
  have hmean_sum : ∑ j : Fin n_t, ∑ b : Fin n_s → SampleState B,
      (P_batch b).toReal * score j b ≤ (n_t : ℝ) / 4 := by
    calc ∑ j : Fin n_t, ∑ b, (P_batch b).toReal * score j b
        ≤ ∑ _j : Fin n_t, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => hmean_each j
      _ = (n_t : ℝ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsub : ∀ grid ∈ P_grid.support,
      grid ∈ (Function.uncurry : (Fin n_t → Fin n_s → SampleState B) → _) ⁻¹'
        {hats : Fin n_t × Fin n_s → SampleState B | ¬ B.nablaInterval κ q
          (medianRat (fun j : Fin n_t =>
            batchMean n_s (B.minChildProb h cs) (fun s => hats (j, s) q)) : ℝ)} →
      grid ∈ {grid | (∑ j : Fin n_t, ∑ b, (P_batch b).toReal * score j b) +
        (Fintype.card (Fin n_t) : ℝ) * (1 / 4 : ℝ) ≤ ∑ j : Fin n_t, score j (grid j)} := by
    intro grid _ hbad
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.uncurry_apply_pair] at hbad ⊢
    set M : Fin n_t → ℚ := fun j => batchMean n_s (B.minChildProb h cs) (fun s => grid j s q)
    have hge_half : (n_t : ℝ) / 2 ≤ ∑ j : Fin n_t, score j (grid j) := by
      by_contra hlt
      push Not at hlt
      have hsum_card : ∑ j : Fin n_t, score j (grid j) =
          (#{j : Fin n_t | isBad (grid j)} : ℝ) := by
        simp [score, Finset.sum_boole]
      rw [hsum_card] at hlt
      have hbad_lt : 2 * #{j : Fin n_t | isBad (grid j)} < n_t := by
        have h2 : (2 * (#{j : Fin n_t | isBad (grid j)} : ℝ)) < (n_t : ℝ) := by linarith
        exact_mod_cast h2
      have hcompl_add : #{j : Fin n_t | B.nablaInterval κ q (M j : ℝ)} +
          #{j : Fin n_t | isBad (grid j)} = n_t := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n_t)))
          (p := fun j : Fin n_t => B.nablaInterval κ q (M j : ℝ))
        simpa [isBad, M, Finset.card_univ, Fintype.card_fin] using h
      have hgood_maj : Fintype.card (Fin n_t) <
          2 * #{j : Fin n_t | B.nablaInterval κ q (M j : ℝ)} := by
        rw [Fintype.card_fin]; omega
      have hlo_cnt : #{j : Fin n_t | B.nablaInterval κ q (M j : ℝ)} ≤
          #{j : Fin n_t | ((B.mods q).card : ℝ) / (1 + κ) ≤ (M j : ℝ)} :=
        Finset.card_le_card fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      have hhi_cnt : #{j : Fin n_t | B.nablaInterval κ q (M j : ℝ)} ≤
          #{j : Fin n_t | (M j : ℝ) ≤ ((B.mods q).card : ℝ) / (1 - κ)} :=
        Finset.card_le_card fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      have hlo := le_medianRat (v := M) (a := ((B.mods q).card : ℝ) / (1 + κ)) (by omega)
      have hhi := medianRat_le (v := M) (b := ((B.mods q).card : ℝ) / (1 - κ)) (by omega)
      exact hbad ⟨hlo, hhi⟩
    rw [Fintype.card_fin]
    linarith
  have hhoeff := (toOuterMeasure_mono_support P_grid hsub).trans
    (Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin n_t => P_batch) score
      hscore_icc (γ := 1 / 4) (by norm_num))
  have hexp_eq : -2 * (Fintype.card (Fin n_t) : ℝ) * (1 / 4 : ℝ) ^ 2 = -(n_t : ℝ) / 8 := by
    rw [Fintype.card_fin]; ring
  rw [hexp_eq] at hhoeff
  have hBpos : (0 : ℝ) < 16 * (B.size : ℝ) := by
    have := B.one_le_size; positivity
  have hle_exp : Real.exp (-(n_t : ℝ) / 8) ≤ 1 / (16 * (B.size : ℝ)) := by
    have harg : -(n_t : ℝ) / 8 ≤ -Real.log (16 * (B.size : ℝ)) := by linarith
    calc Real.exp (-(n_t : ℝ) / 8)
        ≤ Real.exp (-Real.log (16 * (B.size : ℝ))) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log (16 * (B.size : ℝ))))⁻¹ := Real.exp_neg _
      _ = (16 * (B.size : ℝ))⁻¹ := by rw [Real.exp_log hBpos]
      _ = 1 / (16 * (B.size : ℝ)) := by rw [one_div]
  have _ := hnt_pos
  exact hhoeff.trans hle_exp

/-! ### Layer-count helpers -/

/-- Number of nodes in layer `L`. -/
private def layerCard (B : NormalNFBDD n) (L : ℕ) : ℕ :=
  (Finset.univ.filter fun q : Fin B.numNodes => B.layer q = L).card

/-- Sum of node counts over all layers `1, …, 2n` equals the count of positive-layer nodes,
hence is at most `B.size`. -/
private theorem sum_layerCard_pairs_le_size (B : NormalNFBDD n) :
    ∑ k ∈ Finset.range n, (B.layerCard (2 * k + 1) + B.layerCard (2 * k + 2)) ≤ B.size := by
  have heq : ∑ k ∈ Finset.range n, (B.layerCard (2 * k + 1) + B.layerCard (2 * k + 2)) =
      (Finset.univ.filter fun q : Fin B.numNodes => 0 < B.layer q).card := by
    have hpart : (Finset.univ.filter fun q : Fin B.numNodes => 0 < B.layer q) =
        (Finset.range n).biUnion fun k =>
          (Finset.univ.filter fun q : Fin B.numNodes => B.layer q = 2 * k + 1) ∪
          (Finset.univ.filter fun q : Fin B.numNodes => B.layer q = 2 * k + 2) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_union]
      constructor
      · intro hpos
        have hle := B.layer_le_two_mul_n q
        refine ⟨(B.layer q - 1) / 2, by omega, ?_⟩
        omega
      · rintro ⟨k, -, h1 | h2⟩ <;> omega
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_union_of_disjoint]
      · rfl
      · rw [Finset.disjoint_left]
        intro q h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        omega
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  exact heq.le.trans B.card_posLayer_le_size

/-- Sum of even-layer node counts over `k < n` is at most `B.size`. -/
private theorem sum_evenLayerCard_le_size (B : NormalNFBDD n) :
    ∑ k ∈ Finset.range n, B.layerCard (2 * k + 2) ≤ B.size := by
  have hle : ∑ k ∈ Finset.range n, B.layerCard (2 * k + 2) ≤
      ∑ k ∈ Finset.range n, (B.layerCard (2 * k + 1) + B.layerCard (2 * k + 2)) :=
    Finset.sum_le_sum fun k _ => Nat.le_add_left _ _
  exact hle.trans B.sum_layerCard_pairs_le_size

/-! ### Repaired Lemma 8 (`lemma:proba_p(q)`) -/

/-- Layer-by-layer induction invariant for Repaired Lemma 8. -/
private theorem layeredTableLaw_bad_prob_le_aux (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < 1) {n_t n_s : ℕ} (hnt_pos : 0 < n_t)
    (hns : 4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ)) :
    ∀ k : ℕ,
      ((B.layeredTableLaw n_t n_s k).toOuterMeasure
        {h | ¬ B.GoodTableUpTo κ (2 * k) h}).toReal ≤
      (∑ i ∈ Finset.range k, (B.layerCard (2 * i + 2) : ℝ)) / (16 * (B.size : ℝ))
  | 0 => by
    classical
    simp only [layeredTableLaw_zero, Finset.range_zero, Finset.sum_empty, zero_div]
    rw [toOuterMeasure_pure_apply_toReal]
    have hg := B.goodTableUpTo_initTable hκ0.le
    simp [hg]
  | k + 1 => by
    rw [B.layeredTableLaw_succ]
    have hBpos : (0 : ℝ) < 16 * (B.size : ℝ) := by have := B.one_le_size; positivity
    have hstep_bound :
        ((B.layeredTableLaw n_t n_s k |>.bind fun h =>
            let h_odd := B.updateOddTable k h
            (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpOrHat h_odd k).map
              (B.updateEvenTable n_t n_s k h_odd)).toOuterMeasure
          {h | ¬ B.GoodTableUpTo κ (2 * (k + 1)) h}).toReal ≤
        ((B.layeredTableLaw n_t n_s k).toOuterMeasure
          {h | ¬ B.GoodTableUpTo κ (2 * k) h}).toReal +
        (B.layerCard (2 * k + 2) : ℝ) / (16 * (B.size : ℝ)) := by
      refine toOuterMeasure_bind_split_le (B.layeredTableLaw n_t n_s k) _
        {h | ¬ B.GoodTableUpTo κ (2 * k) h} {h | ¬ B.GoodTableUpTo κ (2 * (k + 1)) h}
        (by positivity) fun h hh hnotbad => ?_
      have hG : B.GoodTableUpTo κ (2 * k) h := by
        simpa only [Set.mem_ofPred_eq, not_not] using hnotbad
      have hV : B.ValidTableUpTo (2 * k) h := B.layeredTableLaw_support_valid hnt_pos n_s k hh
      set h_odd := B.updateOddTable k h
      have hV_odd : B.ValidTableUpTo (2 * k + 1) h_odd := B.validTableUpTo_updateOddTable k hV
      have hG_odd : B.GoodTableUpTo κ (2 * k + 1) h_odd :=
        B.goodTableUpTo_updateOddTable hκ0 hκ1 hV hG
      rw [toOuterMeasure_map_apply_toReal]
      set P_hats := Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpOrHat h_odd k
      set Lset : Finset (Fin B.numNodes) :=
        Finset.univ.filter fun q : Fin B.numNodes => B.layer q = 2 * k + 2
      have hsub : ∀ hats ∈ P_hats.support,
          hats ∈ B.updateEvenTable n_t n_s k h_odd ⁻¹'
            {h' | ¬ B.GoodTableUpTo κ (2 * (k + 1)) h'} →
          hats ∈ ⋃ q ∈ Lset, {hats | ¬ B.deltaInterval κ q
            (B.updateEvenTable n_t n_s k h_odd hats q : ℝ)} := by
        intro hats _ hbad
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, GoodTableUpTo] at hbad
        push Not at hbad
        obtain ⟨q, hq0, hql, hnotd⟩ := hbad
        have hq_top : B.layer q = 2 * k + 2 := by
          by_contra hne
          have hle : B.layer q ≤ 2 * k + 1 := by omega
          rw [B.updateEvenTable_eq_of_layer_le n_t n_s k h_odd hats hle] at hnotd
          exact hnotd (hG_odd q hq0 hle)
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_top⟩) hnotd
      have hmono := toOuterMeasure_mono_support P_hats hsub
      have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P_hats Lset
        (fun q => {hats | ¬ B.deltaInterval κ q (B.updateEvenTable n_t n_s k h_odd hats q : ℝ)})
      have heach : ∀ q ∈ Lset,
          (P_hats.toOuterMeasure {hats | ¬ B.deltaInterval κ q
            (B.updateEvenTable n_t n_s k h_odd hats q : ℝ)}).toReal ≤
          1 / (16 * (B.size : ℝ)) := by
        intro q hqmem
        have hl : B.layer q = 2 * k + 2 := (Finset.mem_filter.mp hqmem).2
        have hor := B.isOr_of_layer_even_pos (q := q) (by omega) (by omega)
        cases hk : B.kind q with
        | sink0 => simp [hk] at hor
        | sink1 => simp [hk] at hor
        | decision _ _ _ => simp [hk] at hor
        | orNode cs =>
          have hsub_q : ∀ hats ∈ P_hats.support,
              hats ∈ {hats | ¬ B.deltaInterval κ q
                (B.updateEvenTable n_t n_s k h_odd hats q : ℝ)} →
              hats ∈ {hats | ¬ B.nablaInterval κ q
                (medianRat (fun j : Fin n_t =>
                  batchMean n_s (B.minChildProb h_odd cs) (fun s => hats (j, s) q)) : ℝ)} := by
            intro hats _ hnd hnab
            simp only [Set.mem_ofPred_eq] at hnd hnab
            have hgood := B.claim_hat_rho hκ0 hκ1 hG_odd hl hk (fun r => hats r q) hnab
            rw [B.updateEvenTable_orNode n_t n_s k h_odd hats hl hk] at hnd
            exact hnd hgood
          exact (toOuterMeasure_mono_support P_hats hsub_q).trans
            (B.prob_median_not_nablaInterval_le hκ0 hκ1 hnt_pos hV_odd hG_odd hl hk hns hnt)
      calc (P_hats.toOuterMeasure (B.updateEvenTable n_t n_s k h_odd ⁻¹'
              {h' | ¬ B.GoodTableUpTo κ (2 * (k + 1)) h'})).toReal
          ≤ (P_hats.toOuterMeasure (⋃ q ∈ Lset, {hats | ¬ B.deltaInterval κ q
              (B.updateEvenTable n_t n_s k h_odd hats q : ℝ)})).toReal := hmono
        _ ≤ ∑ q ∈ Lset, (P_hats.toOuterMeasure {hats | ¬ B.deltaInterval κ q
              (B.updateEvenTable n_t n_s k h_odd hats q : ℝ)}).toReal := hunion
        _ ≤ ∑ _q ∈ Lset, (1 / (16 * (B.size : ℝ))) := Finset.sum_le_sum heach
        _ = (B.layerCard (2 * k + 2) : ℝ) / (16 * (B.size : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [Lset, layerCard]; ring
    have ih := B.layeredTableLaw_bad_prob_le_aux hκ0 hκ1 hnt_pos hns hnt k
    calc ((B.layeredTableLaw n_t n_s (k + 1)).toOuterMeasure
            {h | ¬ B.GoodTableUpTo κ (2 * (k + 1)) h}).toReal
        ≤ ((B.layeredTableLaw n_t n_s k).toOuterMeasure
            {h | ¬ B.GoodTableUpTo κ (2 * k) h}).toReal +
          (B.layerCard (2 * k + 2) : ℝ) / (16 * (B.size : ℝ)) := hstep_bound
      _ ≤ (∑ i ∈ Finset.range k, (B.layerCard (2 * i + 2) : ℝ)) / (16 * (B.size : ℝ)) +
          (B.layerCard (2 * k + 2) : ℝ) / (16 * (B.size : ℝ)) := add_le_add ih le_rfl
      _ = (∑ i ∈ Finset.range (k + 1), (B.layerCard (2 * i + 2) : ℝ)) / (16 * (B.size : ℝ)) := by
          rw [Finset.sum_range_succ, add_div]

/-- **Repaired Lemma 8 (`lemma:proba_p(q)`, `main.tex:569-578`)**: under the repaired
layer-partitioned algorithm with sharp parameters
`n_s ≥ 4 (2n + 1) (1 + κ)² / (κ² (1 - κ))` and `n_t ≥ max 1 (8 ln(16 |B|))`, the probability that
any node's estimated probability falls outside `Δ(q)` is at most `1 / 16` (and hence `≤ 1 / 8`). -/
theorem repaired_lemma8 (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n_t n_s : ℕ} (hnt_pos : 0 < n_t)
    (hns : 4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ)) :
    ((B.layeredTableLaw n_t n_s n).toOuterMeasure {h | ¬ B.GoodTable κ h}).toReal ≤ 1 / 16 := by
  have hBpos : (0 : ℝ) < (B.size : ℝ) := by have := B.one_le_size; positivity
  have hsum_le : (∑ i ∈ Finset.range n, (B.layerCard (2 * i + 2) : ℝ)) ≤ (B.size : ℝ) := by
    exact_mod_cast B.sum_evenLayerCard_le_size
  calc ((B.layeredTableLaw n_t n_s n).toOuterMeasure {h | ¬ B.GoodTable κ h}).toReal
      ≤ (∑ i ∈ Finset.range n, (B.layerCard (2 * i + 2) : ℝ)) / (16 * (B.size : ℝ)) :=
        B.layeredTableLaw_bad_prob_le_aux hκ0 hκ1 hnt_pos hns hnt n
    _ ≤ (B.size : ℝ) / (16 * (B.size : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = 1 / 16 := by field_simp [hBpos.ne']

/-! ### Repaired Lemma 9 (`lemma:proba_S(q)`) -/

/-- Single-layer Markov + union bound for `m_groups * n_t * n_s` independent `rpLayer h L` sample
states under `ValidTableUpTo L h` and `GoodTableUpTo κ L h`. -/
private theorem prob_single_layer_overflow_le (B : NormalNFBDD n) {κ : ℝ}
    {L m_groups n_t n_s θ : ℕ} (hL : 0 < L) (hθ : 0 < θ) {h : Fin B.numNodes → ℚ}
    (hV : B.ValidTableUpTo L h) (hG : B.GoodTableUpTo κ L h) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m_groups =>
        Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
          B.rpLayer h L).toOuterMeasure
      {gs | ∃ g r q, B.layer q = L ∧ θ ≤ (gs g r q).card}).toReal ≤
      (m_groups : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (B.layerCard L : ℝ) * (1 + κ) / (θ : ℝ) := by
  classical
  set P := Cslib.Probability.PMF.pi fun _ : Fin m_groups =>
    Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpLayer h L
  set Lset : Finset (Fin B.numNodes) := Finset.univ.filter fun q : Fin B.numNodes => B.layer q = L
  set idx : Finset (Fin m_groups × (Fin n_t × Fin n_s) × Fin B.numNodes) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ Lset)
  have hsub : ∀ gs ∈ P.support,
      gs ∈ {gs | ∃ g r q, B.layer q = L ∧ θ ≤ (gs g r q).card} →
      gs ∈ ⋃ t ∈ idx, {gs | θ ≤ (gs t.1 t.2.1 t.2.2).card} := by
    intro gs _ ⟨g, r, q, hql, hcard⟩
    exact Set.mem_biUnion (x := (g, r, q))
      (Finset.mem_product.mpr ⟨Finset.mem_univ g,
        Finset.mem_product.mpr ⟨Finset.mem_univ r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, hql⟩⟩⟩)
      hcard
  have hmono := toOuterMeasure_mono_support P hsub
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P idx
    (fun t => {gs | θ ≤ (gs t.1 t.2.1 t.2.2).card})
  have hθR : (0 : ℝ) < (θ : ℝ) := Nat.cast_pos.mpr hθ
  have heach : ∀ t ∈ idx,
      (P.toOuterMeasure {gs | θ ≤ (gs t.1 t.2.1 t.2.2).card}).toReal ≤ (1 + κ) / (θ : ℝ) := by
    intro ⟨g, r, q⟩ ht
    have hql : B.layer q = L :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2).2
    have hq0 : q ≠ B.zeroSink := fun hz => by rw [hz, B.layer_zeroSink] at hql; omega
    have hcoord1 : (P.toOuterMeasure {gs | θ ≤ (gs g r q).card}).toReal =
        ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpLayer h L).toOuterMeasure
          {sts | θ ≤ (sts r q).card}).toReal :=
      prob_pi_coord (f := fun _ : Fin m_groups =>
        Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpLayer h L)
        g (fun sts => θ ≤ (sts r q).card)
    have hcoord2 : ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
          B.rpLayer h L).toOuterMeasure {sts | θ ≤ (sts r q).card}).toReal =
        ((B.rpLayer h L).toOuterMeasure {st | (θ : ℝ) ≤ ((st q).card : ℝ)}).toReal := by
      rw [prob_pi_coord (f := fun _ : Fin n_t × Fin n_s => B.rpLayer h L)
        r (fun st => θ ≤ (st q).card)]
      exact toOuterMeasure_congr_support _ fun st _ => by simp [Nat.cast_le]
    rw [hcoord1, hcoord2]
    have hmk := pmf_markov (B.rpLayer h L) (f := fun st => ((st q).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hθR
    rw [B.expect_card_rpLayer hV hql] at hmk
    have hMpos : (0 : ℝ) < (B.mods q).card := Nat.cast_pos.mpr (B.card_mods_pos hq0)
    have hhi : (h q : ℝ) * ((B.mods q).card : ℝ) ≤ 1 + κ := by
      have hg := (hG q hq0 (le_of_eq hql)).2
      have := mul_le_mul_of_nonneg_right hg hMpos.le
      rwa [div_mul_cancel₀ _ hMpos.ne'] at this
    exact hmk.trans (div_le_div_of_nonneg_right hhi hθR.le)
  calc (P.toOuterMeasure {gs | ∃ g r q, B.layer q = L ∧ θ ≤ (gs g r q).card}).toReal
      ≤ (P.toOuterMeasure (⋃ t ∈ idx, {gs | θ ≤ (gs t.1 t.2.1 t.2.2).card})).toReal := hmono
    _ ≤ ∑ t ∈ idx, (P.toOuterMeasure {gs | θ ≤ (gs t.1 t.2.1 t.2.2).card}).toReal := hunion
    _ ≤ ∑ _t ∈ idx, ((1 + κ) / (θ : ℝ)) := Finset.sum_le_sum heach
    _ = (idx.card : ℝ) * ((1 + κ) / (θ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (m_groups : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (B.layerCard L : ℝ) * (1 + κ) / (θ : ℝ) := by
        have hcard : (idx.card : ℝ) =
            (m_groups : ℝ) * ((n_t : ℝ) * (n_s : ℝ) * (B.layerCard L : ℝ)) := by
          dsimp only [idx, Lset, layerCard]
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          push_cast; ring
        rw [hcard]; ring

/-- Inductive bound on `Pr[overflow ∧ GoodTableUpTo κ (2k)]` along `layeredRun` with `rem = n - k`
active groups. -/
private theorem layeredRun_good_and_overflow_le_aux (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < 1) {n_t n_s θ : ℕ} (hnt_pos : 0 < n_t) (hθ : 0 < θ) :
    ∀ k : ℕ, k ≤ n →
      ((B.layeredRun n_t n_s θ k (n - k)).toOuterMeasure
        {st | st.2.1 = true ∧ B.GoodTableUpTo κ (2 * k) st.1}).toReal ≤
      (∑ i ∈ Finset.range k, ((B.layerCard (2 * i + 1) : ℝ) + (B.layerCard (2 * i + 2) : ℝ))) *
        ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ))
  | 0, _ => by
    classical
    simp only [layeredRun, Finset.range_zero, Finset.sum_empty, zero_mul]
    rw [toOuterMeasure_pure_apply_toReal]
    simp
  | k + 1, hk_le => by
    have hrem : n - k = n - (k + 1) + 1 := by omega
    have hstep := B.layeredRun_overflow_step_le n_t n_s θ k (n - (k + 1))
      (fun L h => B.GoodTableUpTo κ L h)
      (fun _ hG => hG.mono (by omega))
      (fun _ hG => hG.mono (by omega))
      (fun _ _ _ heq hG => hG.congr heq)
    rw [← hrem] at hstep
    have hodd_bound :
        (((B.layeredTableLaw n_t n_s k).bind fun h =>
            let h_odd := B.updateOddTable k h
            (Cslib.Probability.PMF.pi fun _ : Fin (n - k) =>
              Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
                B.rpLayer h_odd (2 * k + 1)).map (h_odd, ·)).toOuterMeasure
          {p | B.GoodTableUpTo κ (2 * k + 1) p.1 ∧
            ∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (p.2 g r q).card}).toReal ≤
        (B.layerCard (2 * k + 1) : ℝ) * ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by
      refine toOuterMeasure_bind_toReal_le (B.layeredTableLaw n_t n_s k) _ _ (by positivity)
        fun h hh => ?_
      set h_odd := B.updateOddTable k h
      rw [toOuterMeasure_map_apply_toReal]
      by_cases hG : B.GoodTableUpTo κ (2 * k + 1) h_odd
      · have hV : B.ValidTableUpTo (2 * k + 1) h_odd :=
          B.validTableUpTo_updateOddTable k (B.layeredTableLaw_support_valid hnt_pos n_s k hh)
        have hpre : (fun gs : Fin (n - k) → Fin n_t × Fin n_s → SampleState B => (h_odd, gs)) ⁻¹'
            {p | B.GoodTableUpTo κ (2 * k + 1) p.1 ∧
              ∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (p.2 g r q).card} =
            {gs | ∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (gs g r q).card} := by
          ext gs; simp [hG]
        rw [hpre]
        have h1 := B.prob_single_layer_overflow_le (m_groups := n - k) (n_t := n_t) (n_s := n_s)
          (by omega) hθ hV hG
        have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n k)
        calc ((Cslib.Probability.PMF.pi fun _ : Fin (n - k) =>
                Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
                  B.rpLayer h_odd (2 * k + 1)).toOuterMeasure _).toReal
            ≤ ((n - k : ℕ) : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (B.layerCard (2 * k + 1) : ℝ) *
                (1 + κ) / (θ : ℝ) := h1
          _ = ((n - k : ℕ) : ℝ) *
                ((B.layerCard (2 * k + 1) : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by
              ring
          _ ≤ (n : ℝ) *
                ((B.layerCard (2 * k + 1) : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) :=
              mul_le_mul_of_nonneg_right hnk_le (by positivity)
          _ = (B.layerCard (2 * k + 1) : ℝ) *
                ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by ring
      · have hpre : (fun gs : Fin (n - k) → Fin n_t × Fin n_s → SampleState B => (h_odd, gs)) ⁻¹'
            {p | B.GoodTableUpTo κ (2 * k + 1) p.1 ∧
              ∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (p.2 g r q).card} = ∅ := by
          ext gs; simp [hG]
        rw [hpre, toOuterMeasure_empty_toReal]; positivity
    have heven_bound :
        (((B.layeredTableLaw n_t n_s (k + 1)).bind fun h =>
            (Cslib.Probability.PMF.pi fun _ : Fin (n - (k + 1)) =>
              Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
                B.rpLayer h (2 * k + 2)).map (h, ·)).toOuterMeasure
          {p | B.GoodTableUpTo κ (2 * k + 2) p.1 ∧
            ∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (p.2 g r q).card}).toReal ≤
        (B.layerCard (2 * k + 2) : ℝ) * ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by
      refine toOuterMeasure_bind_toReal_le (B.layeredTableLaw n_t n_s (k + 1)) _ _ (by positivity)
        fun h hh => ?_
      rw [toOuterMeasure_map_apply_toReal]
      by_cases hG : B.GoodTableUpTo κ (2 * k + 2) h
      · have hV : B.ValidTableUpTo (2 * k + 2) h := by
          simpa [Nat.mul_add] using B.layeredTableLaw_support_valid hnt_pos n_s (k + 1) hh
        have hpre : (fun gs : Fin (n - (k + 1)) → Fin n_t × Fin n_s → SampleState B =>
              (h, gs)) ⁻¹'
            {p | B.GoodTableUpTo κ (2 * k + 2) p.1 ∧
              ∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (p.2 g r q).card} =
            {gs | ∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (gs g r q).card} := by
          ext gs; simp [hG]
        rw [hpre]
        have h1 := B.prob_single_layer_overflow_le (m_groups := n - (k + 1))
          (n_t := n_t) (n_s := n_s) (by omega) hθ hV hG
        have hnk_le : ((n - (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n (k + 1))
        calc ((Cslib.Probability.PMF.pi fun _ : Fin (n - (k + 1)) =>
                Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
                  B.rpLayer h (2 * k + 2)).toOuterMeasure _).toReal
            ≤ ((n - (k + 1) : ℕ) : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (B.layerCard (2 * k + 2) : ℝ) *
                (1 + κ) / (θ : ℝ) := h1
          _ = ((n - (k + 1) : ℕ) : ℝ) *
                ((B.layerCard (2 * k + 2) : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by
              ring
          _ ≤ (n : ℝ) *
                ((B.layerCard (2 * k + 2) : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) :=
              mul_le_mul_of_nonneg_right hnk_le (by positivity)
          _ = (B.layerCard (2 * k + 2) : ℝ) *
                ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by ring
      · have hpre : (fun gs : Fin (n - (k + 1)) → Fin n_t × Fin n_s → SampleState B =>
            (h, gs)) ⁻¹'
            {p | B.GoodTableUpTo κ (2 * k + 2) p.1 ∧
              ∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (p.2 g r q).card} = ∅ := by
          ext gs; simp [hG]
        rw [hpre, toOuterMeasure_empty_toReal]; positivity
    have ih := B.layeredRun_good_and_overflow_le_aux hκ0 hκ1 (n_s := n_s) hnt_pos hθ k (by omega)
    calc ((B.layeredRun n_t n_s θ (k + 1) (n - (k + 1))).toOuterMeasure
            {st | st.2.1 = true ∧ B.GoodTableUpTo κ (2 * (k + 1)) st.1}).toReal
        ≤ (∑ i ∈ Finset.range k, ((B.layerCard (2 * i + 1) : ℝ) + (B.layerCard (2 * i + 2) : ℝ))) *
            ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) +
          (B.layerCard (2 * k + 1) : ℝ) * ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) +
          (B.layerCard (2 * k + 2) : ℝ) * ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) :=
          hstep.trans (add_le_add (add_le_add ih hodd_bound) heven_bound)
      _ = (∑ i ∈ Finset.range (k + 1),
            ((B.layerCard (2 * i + 1) : ℝ) + (B.layerCard (2 * i + 2) : ℝ))) *
            ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := by
          rw [Finset.sum_range_succ]; ring

/-- Joint `(overflow ∧ GoodTable)` bound: for `θ ≥ 16 n n_t n_s (1 + κ) |B|`, the probability
that `layeredRun` overflows while maintaining a good table is at most `1 / 16`. -/
theorem repaired_lemma9_good_and_overflow (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n_t n_s θ : ℕ} (hnt_pos : 0 < n_t) (hθ_pos : 0 < θ)
    (hθ : 16 * (n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) * (B.size : ℝ) ≤ (θ : ℝ)) :
    ((B.layeredRun n_t n_s θ n 0).toOuterMeasure
      {st | st.2.1 = true ∧ B.GoodTable κ st.1}).toReal ≤ 1 / 16 := by
  have haux := B.layeredRun_good_and_overflow_le_aux hκ0 hκ1 (n_s := n_s) hnt_pos hθ_pos n le_rfl
  rw [Nat.sub_self] at haux
  have hsum_le :
      (∑ i ∈ Finset.range n, ((B.layerCard (2 * i + 1) : ℝ) + (B.layerCard (2 * i + 2) : ℝ))) ≤
      (B.size : ℝ) := by
    exact_mod_cast B.sum_layerCard_pairs_le_size
  have hθR : (0 : ℝ) < (θ : ℝ) := Nat.cast_pos.mpr hθ_pos
  calc ((B.layeredRun n_t n_s θ n 0).toOuterMeasure
          {st | st.2.1 = true ∧ B.GoodTable κ st.1}).toReal
      ≤ (∑ i ∈ Finset.range n, ((B.layerCard (2 * i + 1) : ℝ) + (B.layerCard (2 * i + 2) : ℝ))) *
          ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) := haux
    _ ≤ (B.size : ℝ) * ((n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) / (θ : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ hθR (by norm_num)]
        linarith

/-- Combined failure bound: under the sharp parameters of Repaired Lemmas 8 and 9,
`Pr[overflow ∨ ¬ GoodTable κ h] ≤ 1 / 8`. -/
theorem repaired_lemma9_bad_or_overflow (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n_t n_s θ : ℕ} (hnt_pos : 0 < n_t) (hθ_pos : 0 < θ)
    (hns : 4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ))
    (hθ : 16 * (n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) * (B.size : ℝ) ≤ (θ : ℝ)) :
    ((B.layeredRun n_t n_s θ n 0).toOuterMeasure
      {st | st.2.1 = true ∨ ¬ B.GoodTable κ st.1}).toReal ≤ 1 / 8 := by
  have hsub : ∀ st ∈ (B.layeredRun n_t n_s θ n 0).support,
      st ∈ {st | st.2.1 = true ∨ ¬ B.GoodTable κ st.1} →
      st ∈ {st | st.2.1 = true ∧ B.GoodTable κ st.1} ∪
        {st | ¬ B.GoodTable κ st.1} := by
    intro st _ hmem
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hmem ⊢
    by_cases hG : B.GoodTable κ st.1
    · rcases hmem with hov | hng
      · exact Or.inl ⟨hov, hG⟩
      · exact absurd hG hng
    · exact Or.inr hG
  have h1 := (toOuterMeasure_mono_support_any (B.layeredRun n_t n_s θ n 0) hsub).trans
    (toOuterMeasure_union_toReal_le (B.layeredRun n_t n_s θ n 0) _ _)
  have hbad_eq : ((B.layeredRun n_t n_s θ n 0).toOuterMeasure
      {st | ¬ B.GoodTable κ st.1}).toReal =
      ((B.layeredTableLaw n_t n_s n).toOuterMeasure {h | ¬ B.GoodTable κ h}).toReal := by
    have hpre : {st : (Fin B.numNodes → ℚ) × Bool ×
        (Fin 0 → Fin n_t × Fin n_s → SampleState B) | ¬ B.GoodTable κ st.1} =
        Prod.fst ⁻¹' {h | ¬ B.GoodTable κ h} := rfl
    rw [hpre, ← toOuterMeasure_map_apply_toReal, B.layeredRun_table_marginal_eq]
  rw [hbad_eq] at h1
  have h9 := B.repaired_lemma9_good_and_overflow hκ0 hκ1 hnt_pos hθ_pos hθ
  have h8 := B.repaired_lemma8 hκ0 hκ1 hnt_pos hns hnt
  linarith

/-- **Repaired Lemma 9 (`lemma:proba_S(q)`, `main.tex:579-585`)**: under the repaired
layer-partitioned algorithm with sharp parameters
`n_s ≥ 4 (2n + 1) (1 + κ)² / (κ² (1 - κ))`, `n_t ≥ max 1 (8 ln(16 |B|))`, and
`θ ≥ 16 n n_t n_s (1 + κ) |B|`, the overflow (interruption) probability is at most `1 / 8`. -/
theorem repaired_lemma9 (B : NormalNFBDD n) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n_t n_s θ : ℕ} (hnt_pos : 0 < n_t) (hθ_pos : 0 < θ)
    (hns : 4 * (2 * (n : ℝ) + 1) * (1 + κ) ^ 2 / (κ ^ 2 * (1 - κ)) ≤ (n_s : ℝ))
    (hnt : 8 * Real.log (16 * (B.size : ℝ)) ≤ (n_t : ℝ))
    (hθ : 16 * (n : ℝ) * (n_t : ℝ) * (n_s : ℝ) * (1 + κ) * (B.size : ℝ) ≤ (θ : ℝ)) :
    ((B.layeredRun n_t n_s θ n 0).toOuterMeasure {st | st.2.1 = true}).toReal ≤ 1 / 8 :=
  (toOuterMeasure_mono_support_any (B.layeredRun n_t n_s θ n 0)
    fun _ _ hov => Or.inl hov).trans
    (B.repaired_lemma9_bad_or_overflow hκ0 hκ1 hnt_pos hθ_pos hns hnt hθ)

end NormalNFBDD

end Papers.arxiv_2406_16515
