module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Sokolovskii, Parv Agarwal, Luis
   Alberto Croquevielle, Zijian Zhou, Thomas Heinis, "Coding Over Coupon Collector Channels for
   Combinatorial Motif-Based DNA Storage", arXiv:2406.04141 (v1),
   https://arxiv.org/abs/2406.04141v1, DOI: https://doi.org/10.1109/TCOMM.2024.3506938. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Papers.arxiv_2406_04141.CouponCollectorChannel
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Non-Binary LDPC Decoders, SC-LDPC Ensembles, and Library Splitting

Formalizes Section 4 and the running numerical parameter instances of
Section 5 of Sokolovskii et al.:
- Prime-field alphabet embedding into $\mathrm{GF}(q)$ (`ZMod q`), multiplicative rate-loss factor
  $\log_2 q / \log_2 \binom{n}{k}$, parity-check codes $\mathbf{H}\mathbf{x}_{\mathsf{cw}} = 0$,
  and Tanner graph neighborhoods $N_i, M_j$.
- Section 4.1: set-based belief propagation decoder, codeword soundness invariance,
  monotonic shrinking, and finite termination.
- Section 4.2: $q$-ary sum-product algorithm (QSPA) message updates and
  equivalence of the check-node update for binary parity-check matrices with circular convolution
  over $\mathrm{GF}(q)$.
- Section 4.3: protograph-based terminated
  $(d_{\mathsf{v}}, d_{\mathsf{c}}, L_{\mathsf{p}}, N_{\mathsf{p}})$ SC-LDPC ensemble, boundary
  degree reduction, design rate $R_{\mathsf{SC}} = 1 - (d_{\mathsf{v}}/d_{\mathsf{c}})
  (1 + (d_{\mathsf{v}} - 1)/L_{\mathsf{p}})$, and limit
  $R_{\mathsf{SC}} \to 1 - d_{\mathsf{v}} / d_{\mathsf{c}}$ as $L_{\mathsf{p}} \to \infty$.
- Section 4.4: central binomial information-density bounds and
  asymptotic expansion $\log_2 \binom{2m}{m} = 2m - \log_2 \sqrt{\pi m} + o(1)$,
  library-splitting alphabet size
  $\binom{\tilde{n}}{\tilde{k}}^a$, linear growth rate, and sub-channel binomial-averaged capacity
  $\mathcal{C}_{a \times \mathsf{CC}}$.

## Main declarations

- `Papers.arxiv_2406_04141.primeAlphabetRateLoss`, `Papers.arxiv_2406_04141.ParityCheckCode`,
  `Papers.arxiv_2406_04141.varNeighbors`, `Papers.arxiv_2406_04141.checkNeighbors`,
  `Papers.arxiv_2406_04141.tannerGraph`.
- `Papers.arxiv_2406_04141.setDecoderCNUpdate`, `Papers.arxiv_2406_04141.setDecoderVNUpdate`,
  `Papers.arxiv_2406_04141.setDecoderRun`,
  `Papers.arxiv_2406_04141.mem_setDecoderRun_of_mulVec_eq_zero`,
  `Papers.arxiv_2406_04141.setDecoderRun_antitone`,
  `Papers.arxiv_2406_04141.exists_setDecoder_fixedPoint`.
- `Papers.arxiv_2406_04141.qspaCNUpdate`, `Papers.arxiv_2406_04141.qspaVNUpdateUnnorm`,
  `Papers.arxiv_2406_04141.circConv`, `Papers.arxiv_2406_04141.finsetCircConv`,
  `Papers.arxiv_2406_04141.qspaCNUpdate_eq_finsetCircConv_neg`.
- `Papers.arxiv_2406_04141.SCLDPCParams`, `Papers.arxiv_2406_04141.scProtographAdj`,
  `Papers.arxiv_2406_04141.scDesignRate`, `Papers.arxiv_2406_04141.tendsto_scDesignRate`.
- `Papers.arxiv_2406_04141.logb_two_mul_choose_lt`,
  `Papers.arxiv_2406_04141.lt_logb_two_mul_choose`,
  `Papers.arxiv_2406_04141.tendsto_logb_two_mul_choose_sub`,
  `Papers.arxiv_2406_04141.SplitSymbol`, `Papers.arxiv_2406_04141.splitChannelCapacity`,
  `Papers.arxiv_2406_04141.runningExampleWitnesses`.
-/

@[expose] public section

open scoped BigOperators
open Filter Finset Matrix

namespace Papers.arxiv_2406_04141

section TannerGraphAndCodes

/-- Multiplicative information-rate loss factor `log₂ q / log₂ binom(n, k)` incurred by mapping
`q` combinatorial symbols into the prime field `GF(q)` (`\label{sec:ldpc}`, line 682). -/
noncomputable def primeAlphabetRateLoss (n k q : ℕ) : ℝ :=
  Real.logb 2 q / Real.logb 2 (n.choose k)

/-- Definitional unfolding of `primeAlphabetRateLoss`. -/
lemma primeAlphabetRateLoss_def (n k q : ℕ) :
    primeAlphabetRateLoss n k q = Real.logb 2 q / Real.logb 2 (n.choose k) :=
  rfl

/-- `primeAlphabetRateLoss n k q ≤ 1` whenever `1 ≤ q ≤ binom(n, k)` and `2 ≤ binom(n, k)`. -/
theorem primeAlphabetRateLoss_le_one {n k q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ n.choose k)
    (hch : 2 ≤ n.choose k) :
    primeAlphabetRateLoss n k q ≤ 1 := by
  rw [primeAlphabetRateLoss_def]
  have hden : 0 < Real.logb 2 (n.choose k) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n.choose k by omega))
  rw [div_le_one hden]
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.2 (by omega))
    (Nat.cast_pos.2 (by omega))).2 (Nat.cast_le.2 hq)

/-- Linear code over `ZMod q` defined by the parity-check equation `H *ᵥ x = 0`
(`\label{sec:ldpc}`, line 678). -/
def ParityCheckCode {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q)) : Type :=
  {x : Fin N → ZMod q // H.mulVec x = 0}

/-- Variable-node neighborhood `N_i = {j : Fin N | H i j ≠ 0}` of check node `c_i`
(`\label{sec:ldpc}`, line 679). -/
def varNeighbors {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q)) (i : Fin M) :
    Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ H i j ≠ 0

/-- Definitional unfolding of `varNeighbors`. -/
lemma varNeighbors_def {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q)) (i : Fin M) :
    varNeighbors H i = Finset.univ.filter fun j : Fin N ↦ H i j ≠ 0 :=
  rfl

/-- Check-node neighborhood `M_j = {i : Fin M | H i j ≠ 0}` of variable node `v_j`
(`\label{sec:ldpc}`, line 679). -/
def checkNeighbors {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q)) (j : Fin N) :
    Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ H i j ≠ 0

/-- Definitional unfolding of `checkNeighbors`. -/
lemma checkNeighbors_def {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q)) (j : Fin N) :
    checkNeighbors H j = Finset.univ.filter fun i : Fin M ↦ H i j ≠ 0 :=
  rfl

/-- Duality equivalence `j ∈ varNeighbors H i ↔ i ∈ checkNeighbors H j`. -/
@[simp, grind =]
theorem mem_varNeighbors_iff_mem_checkNeighbors {M N q : ℕ}
    (H : Matrix (Fin M) (Fin N) (ZMod q)) (i : Fin M) (j : Fin N) :
    j ∈ varNeighbors H i ↔ i ∈ checkNeighbors H j := by
  simp [varNeighbors_def, checkNeighbors_def]

/-- Bipartite Tanner graph on `Fin M ⊕ Fin N` with an edge between check node `inl i` and
variable node `inr j` iff `H i j ≠ 0` (`\label{sec:ldpc}`, line 679). -/
def tannerGraph {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q)) :
    SimpleGraph (Fin M ⊕ Fin N) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => H i j ≠ 0
    | Sum.inr j, Sum.inl i => H i j ≠ 0
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

end TannerGraphAndCodes

section SetBasedDecoder

/-- Pairwise Minkowski sum `A + B = {a + b | a ∈ A, b ∈ B}` of finite subsets of `ZMod q`
(`\label{sse:no_interference}`, line 697). -/
def setAdd {q : ℕ} (A B : Finset (ZMod q)) : Finset (ZMod q) :=
  (A ×ˢ B).image fun p ↦ p.1 + p.2

/-- Definitional unfolding of `setAdd`. -/
lemma setAdd_def {q : ℕ} (A B : Finset (ZMod q)) :
    setAdd A B = (A ×ˢ B).image fun p ↦ p.1 + p.2 :=
  rfl

/-- Membership characterization for `setAdd`. -/
@[simp, grind =]
theorem mem_setAdd_iff {q : ℕ} {A B : Finset (ZMod q)} {x : ZMod q} :
    x ∈ setAdd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  simp only [setAdd_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

/-- Scalar multiplication `c • A = {c * a | a ∈ A}` of a finite subset of `ZMod q`
(`\label{sse:no_interference}`, line 697). -/
def setSmul {q : ℕ} (c : ZMod q) (A : Finset (ZMod q)) : Finset (ZMod q) :=
  A.image fun a ↦ c * a

/-- Definitional unfolding of `setSmul`. -/
lemma setSmul_def {q : ℕ} (c : ZMod q) (A : Finset (ZMod q)) :
    setSmul c A = A.image fun a ↦ c * a :=
  rfl

/-- Membership characterization for `setSmul`. -/
@[simp, grind =]
theorem mem_setSmul_iff {q : ℕ} {c : ZMod q} {A : Finset (ZMod q)} {x : ZMod q} :
    x ∈ setSmul c A ↔ ∃ a ∈ A, c * a = x := by
  simp [setSmul_def]

/-- Finite Minkowski sum `{∑ t ∈ I, f t | ∀ t ∈ I, f t ∈ F t}` over an index finset `I`. -/
def finsetSetSum {ι : Type*} [DecidableEq ι] {q : ℕ}
    (I : Finset ι) (F : ι → Finset (ZMod q)) : Finset (ZMod q) :=
  (I.pi F).image fun f ↦ ∑ t ∈ I.attach, f t.1 t.2

/-- If `f t ∈ F t` for every `t ∈ I`, then `∑ t ∈ I, f t ∈ finsetSetSum I F`. -/
theorem sum_mem_finsetSetSum {ι : Type*} [DecidableEq ι] {q : ℕ}
    (I : Finset ι) (F : ι → Finset (ZMod q)) (f : ι → ZMod q)
    (hf : ∀ t ∈ I, f t ∈ F t) :
    (∑ t ∈ I, f t) ∈ finsetSetSum I F :=
  Finset.mem_image.2 ⟨fun t _ ↦ f t, Finset.mem_pi.2 hf, Finset.sum_attach I f⟩

/-- Check-node message update `S_{ij} = -h_{ij}^{-1} ∑_{t ∈ N_i \ {j}} h_{it} S_t` for the
interference-free set-based decoder. -/
def setDecoderCNUpdate {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (S : Fin N → Finset (ZMod q)) (i : Fin M) (j : Fin N) : Finset (ZMod q) :=
  setSmul (-(H i j)⁻¹)
    (finsetSetSum ((varNeighbors H i).erase j) fun t ↦ setSmul (H i t) (S t))

/-- Definitional unfolding of `setDecoderCNUpdate`. -/
lemma setDecoderCNUpdate_def {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (S : Fin N → Finset (ZMod q)) (i : Fin M) (j : Fin N) :
    setDecoderCNUpdate H S i j =
      setSmul (-(H i j)⁻¹)
        (finsetSetSum ((varNeighbors H i).erase j) fun t ↦ setSmul (H i t) (S t)) :=
  rfl

/-- Variable-node update `S_j ← (⋂_{i ∈ M_j} S_{ij}) ∩ S_j`. -/
def setDecoderVNUpdate {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (S : Fin N → Finset (ZMod q)) (j : Fin N) : Finset (ZMod q) :=
  (S j).filter fun a ↦ ∀ i ∈ checkNeighbors H j, a ∈ setDecoderCNUpdate H S i j

/-- Definitional unfolding of `setDecoderVNUpdate`. -/
lemma setDecoderVNUpdate_def {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (S : Fin N → Finset (ZMod q)) (j : Fin N) :
    setDecoderVNUpdate H S j =
      (S j).filter fun a ↦ ∀ i ∈ checkNeighbors H j, a ∈ setDecoderCNUpdate H S i j :=
  rfl

/-- One synchronous iteration of the set-based decoder (`\label{eq:noint_cnupdate}`--
`\label{eq:noint_vnupdate}`). -/
def setDecoderStep {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (S : Fin N → Finset (ZMod q)) : Fin N → Finset (ZMod q) :=
  fun j ↦ setDecoderVNUpdate H S j

/-- `T` iterations of the set-based decoder starting from initial possibility sets `S₀`. -/
def setDecoderRun {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (S₀ : Fin N → Finset (ZMod q)) : ℕ → Fin N → Finset (ZMod q)
  | 0 => S₀
  | T + 1 => setDecoderStep H (setDecoderRun H S₀ T)

/-- Check-node soundness over `GF(q)` (`Fact (Nat.Prime q)`): if `H *ᵥ x = 0`,
`j ∈ varNeighbors H i`, and `x t ∈ S t` for all `t ∈ varNeighbors H i`, then
`x j ∈ setDecoderCNUpdate H S i j`. -/
theorem mem_setDecoderCNUpdate_of_mulVec_eq_zero {M N q : ℕ} [Fact (Nat.Prime q)]
    {H : Matrix (Fin M) (Fin N) (ZMod q)} {x : Fin N → ZMod q} (hx : H.mulVec x = 0)
    {S : Fin N → Finset (ZMod q)} (hS : ∀ t : Fin N, x t ∈ S t)
    {i : Fin M} {j : Fin N} (hj : j ∈ varNeighbors H i) :
    x j ∈ setDecoderCNUpdate H S i j := by
  rw [setDecoderCNUpdate_def, mem_setSmul_iff]
  refine ⟨∑ t ∈ (varNeighbors H i).erase j, H i t * x t,
    sum_mem_finsetSetSum _ _ _ fun t _ ↦ mem_setSmul_iff.2 ⟨x t, hS t, rfl⟩, ?_⟩
  have hrow0 : ∑ t : Fin N, H i t * x t = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hx i
  have hsupp : ∑ t ∈ varNeighbors H i, H i t * x t = 0 := by
    rw [← hrow0, varNeighbors_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs with ht <;> simp_all
  have hsplit := Finset.add_sum_erase (varNeighbors H i) (fun t ↦ H i t * x t) hj
  rw [hsupp] at hsplit
  have hij_ne : H i j ≠ 0 := (Finset.mem_filter.1 hj).2
  have hsolve : ∑ t ∈ (varNeighbors H i).erase j, H i t * x t = -(H i j * x j) := by
    linear_combination hsplit
  rw [hsolve]
  calc -(H i j)⁻¹ * -(H i j * x j)
      = ((H i j)⁻¹ * H i j) * x j := by ring
    _ = 1 * x j := by rw [inv_mul_cancel₀ hij_ne]
    _ = x j := one_mul _

/-- **Soundness invariance of the set-based decoder**: any codeword `x` (`H *ᵥ x = 0`) contained in
the initial compatible symbol sets `S₀` remains in `setDecoderRun H S₀ T j` for every iteration `T`
and every variable node `j`. -/
theorem mem_setDecoderRun_of_mulVec_eq_zero {M N q : ℕ} [Fact (Nat.Prime q)]
    {H : Matrix (Fin M) (Fin N) (ZMod q)} {x : Fin N → ZMod q} (hx : H.mulVec x = 0)
    {S₀ : Fin N → Finset (ZMod q)} (hS₀ : ∀ j : Fin N, x j ∈ S₀ j) (T : ℕ) (j : Fin N) :
    x j ∈ setDecoderRun H S₀ T j := by
  induction T generalizing j with
  | zero => exact hS₀ j
  | succ T ih =>
    simp only [setDecoderRun, setDecoderStep, setDecoderVNUpdate_def, Finset.mem_filter]
    refine ⟨ih j, fun i hi ↦ ?_⟩
    exact mem_setDecoderCNUpdate_of_mulVec_eq_zero hx ih
      ((mem_varNeighbors_iff_mem_checkNeighbors H i j).2 hi)

/-- Monotonicity of the set-based decoder:
`setDecoderRun H S₀ (T + 1) j ⊆ setDecoderRun H S₀ T j`. -/
theorem setDecoderRun_succ_subset {M N q : ℕ}
    (H : Matrix (Fin M) (Fin N) (ZMod q)) (S₀ : Fin N → Finset (ZMod q)) (T : ℕ) (j : Fin N) :
    setDecoderRun H S₀ (T + 1) j ⊆ setDecoderRun H S₀ T j := by
  intro a ha
  simp only [setDecoderRun, setDecoderStep, setDecoderVNUpdate_def, Finset.mem_filter] at ha
  exact ha.1

/-- Antitonicity of `setDecoderRun H S₀` in the iteration index `T`. -/
theorem setDecoderRun_antitone {M N q : ℕ}
    (H : Matrix (Fin M) (Fin N) (ZMod q)) (S₀ : Fin N → Finset (ZMod q)) :
    Antitone (setDecoderRun H S₀) :=
  antitone_nat_of_succ_le fun T j ↦ setDecoderRun_succ_subset H S₀ T j

/-- **Finite termination of the set-based decoder (`\label{sse:no_interference}`, step 3)**:
there exists `T ≤ N * q` at which `setDecoderRun H S₀ (T + 1) = setDecoderRun H S₀ T`. -/
theorem exists_setDecoder_fixedPoint {M N q : ℕ} [NeZero q]
    (H : Matrix (Fin M) (Fin N) (ZMod q)) (S₀ : Fin N → Finset (ZMod q)) :
    ∃ T ≤ N * q, setDecoderRun H S₀ (T + 1) = setDecoderRun H S₀ T := by
  let totalCard : ℕ → ℕ := fun t ↦ ∑ j : Fin N, #(setDecoderRun H S₀ t j)
  have hanti : ∀ t : ℕ, totalCard (t + 1) ≤ totalCard t := fun t ↦
    Finset.sum_le_sum fun j _ ↦ Finset.card_le_card (setDecoderRun_succ_subset H S₀ t j)
  have hbound : totalCard 0 ≤ N * q := by
    have hle : ∀ j : Fin N, #(S₀ j) ≤ q := fun j ↦
      (Finset.card_le_univ (S₀ j)).trans_eq (ZMod.card q)
    calc totalCard 0
        = ∑ j : Fin N, #(S₀ j) := rfl
      _ ≤ ∑ _j : Fin N, q := Finset.sum_le_sum fun j _ ↦ hle j
      _ = N * q := by simp
  by_contra hno
  push Not at hno
  have hstrict : ∀ t ≤ N * q, totalCard (t + 1) < totalCard t := by
    intro t ht
    have hne := hno t ht
    have hex : ∃ j : Fin N, setDecoderRun H S₀ (t + 1) j ≠ setDecoderRun H S₀ t j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hss : setDecoderRun H S₀ (t + 1) j₀ ⊂ setDecoderRun H S₀ t j₀ :=
      Finset.ssubset_iff_subset_ne.2 ⟨setDecoderRun_succ_subset H S₀ t j₀, hj₀⟩
    exact Finset.sum_lt_sum (fun j _ ↦ Finset.card_le_card (setDecoderRun_succ_subset H S₀ t j))
      ⟨j₀, Finset.mem_univ j₀, Finset.card_lt_card hss⟩
  have hdesc : ∀ t ≤ N * q + 1, totalCard t + t ≤ totalCard 0 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstrict t (by omega)
      omega
  have hcontra := hdesc (N * q + 1) le_rfl
  omega

end SetBasedDecoder

section QSPAAndCircularConvolution

/-- QSPA check-node message update `S_{ij}^a`:
sum over assignments `s : (N_i \ {j}) → ZMod q` satisfying `∑ t, H i t * s t + H i j * a = 0` of
`∏ t, Q i t (s t)`. -/
def qspaCNUpdate {M N q : ℕ} [NeZero q] (H : Matrix (Fin M) (Fin N) (ZMod q))
    (Q : Fin M → Fin N → ZMod q → ℝ) (i : Fin M) (j : Fin N) (a : ZMod q) : ℝ :=
  ∑ s : ((varNeighbors H i).erase j) → ZMod q,
    (if (∑ t : (varNeighbors H i).erase j, H i t.1 * s t) + H i j * a = 0 then (1 : ℝ) else 0) *
      ∏ t : (varNeighbors H i).erase j, Q i t.1 (s t)

/-- Definitional unfolding of `qspaCNUpdate`. -/
lemma qspaCNUpdate_def {M N q : ℕ} [NeZero q] (H : Matrix (Fin M) (Fin N) (ZMod q))
    (Q : Fin M → Fin N → ZMod q → ℝ) (i : Fin M) (j : Fin N) (a : ZMod q) :
    qspaCNUpdate H Q i j a =
      ∑ s : ((varNeighbors H i).erase j) → ZMod q,
        (if (∑ t : (varNeighbors H i).erase j, H i t.1 * s t) + H i j * a = 0 then (1 : ℝ) else 0) *
          ∏ t : (varNeighbors H i).erase j, Q i t.1 (s t) :=
  rfl

/-- Unnormalized QSPA variable-node message update `P_j^a * ∏_{t ∈ M_j \ {i}} S_{tj}^a`. -/
def qspaVNUpdateUnnorm {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (P : Fin N → ZMod q → ℝ) (S : Fin M → Fin N → ZMod q → ℝ)
    (i : Fin M) (j : Fin N) (a : ZMod q) : ℝ :=
  P j a * ∏ t ∈ (checkNeighbors H j).erase i, S t j a

/-- Definitional unfolding of `qspaVNUpdateUnnorm`. -/
lemma qspaVNUpdateUnnorm_def {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (P : Fin N → ZMod q → ℝ) (S : Fin M → Fin N → ZMod q → ℝ)
    (i : Fin M) (j : Fin N) (a : ZMod q) :
    qspaVNUpdateUnnorm H P S i j a = P j a * ∏ t ∈ (checkNeighbors H j).erase i, S t j a :=
  rfl

/-- Symbol-wise MAP posterior score `P_j^a * ∏_{t ∈ M_j} S_{tj}^a`. -/
def qspaPosteriorScore {M N q : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod q))
    (P : Fin N → ZMod q → ℝ) (S : Fin M → Fin N → ZMod q → ℝ)
    (j : Fin N) (a : ZMod q) : ℝ :=
  P j a * ∏ t ∈ checkNeighbors H j, S t j a

/-- Circular convolution `(f ⊛ g)(a) = ∑_{b ∈ ZMod q} f(b) * g(a - b)` over `ZMod q`. -/
def circConv {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) (a : ZMod q) : ℝ :=
  ∑ b : ZMod q, f b * g (a - b)

/-- Definitional unfolding of `circConv`. -/
lemma circConv_def {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) (a : ZMod q) :
    circConv f g a = ∑ b : ZMod q, f b * g (a - b) :=
  rfl

private lemma circConv_comm {q : ℕ} [NeZero q] (f g : ZMod q → ℝ) :
    circConv f g = circConv g f := by
  funext a
  simp only [circConv_def]
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b ↦ ?_
  simp [mul_comm]

private lemma circConv_assoc {q : ℕ} [NeZero q] (f g h : ZMod q → ℝ) :
    circConv (circConv f g) h = circConv f (circConv g h) := by
  funext a
  simp only [circConv_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun c ↦ ?_
  simp only [Equiv.subRight_apply]
  have hsub : a - c = a - b - (c - b) := by ring
  rw [hsub]
  ring

section FinsetCircConv

theorem instCommCircConv {q : ℕ} [inst : NeZero q] :
    Std.Commutative (@circConv q inst) :=
  ⟨circConv_comm⟩

theorem instAssocCircConv {q : ℕ} [inst : NeZero q] :
    Std.Associative (@circConv q inst) :=
  ⟨circConv_assoc⟩

attribute [local instance] instCommCircConv instAssocCircConv

/-- Iterated circular convolution over a finite index set `I` with unit impulse
`fun a ↦ if a = 0 then 1 else 0`. -/
def finsetCircConv {ι : Type*} {q : ℕ} [NeZero q]
    (I : Finset ι) (F : ι → ZMod q → ℝ) : ZMod q → ℝ :=
  Finset.fold circConv (fun a : ZMod q ↦ if a = 0 then (1 : ℝ) else 0) F I

/-- Expansion of `finsetCircConv I F a` as a sum over all `s : I → ZMod q` summing to `a`. -/
theorem finsetCircConv_eq_sum {ι : Type*} [DecidableEq ι] {q : ℕ} [NeZero q]
    (I : Finset ι) (F : ι → ZMod q → ℝ) (a : ZMod q) :
    finsetCircConv I F a =
      ∑ s : I → ZMod q, (if (∑ t : I, s t) = a then (1 : ℝ) else 0) * ∏ t : I, F t.1 (s t) := by
  induction I using Finset.induction_on generalizing a with
  | empty =>
    simp [finsetCircConv, eq_comm]
  | insert u s hu ih =>
    have hfold : finsetCircConv (insert u s) F = circConv (F u) (finsetCircConv s F) := by
      unfold finsetCircConv
      exact Finset.fold_insert hu
    rw [hfold, circConv_def]
    simp_rw [ih, Finset.mul_sum]
    let e : (↥(insert u s) → ZMod q) ≃ ZMod q × (↥s → ZMod q) :=
      { toFun := fun f ↦ (f ⟨u, Finset.mem_insert_self u s⟩,
          fun t ↦ f ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
        invFun := fun p t ↦ if ht : t.1 = u then p.1 else
          p.2 ⟨t.1, (Finset.mem_insert.1 t.2).resolve_left ht⟩
        left_inv := fun f ↦ funext fun ⟨t, ht⟩ ↦ by
          by_cases htu : t = u
          · subst htu
            simp
          · simp [htu]
        right_inv := fun ⟨b, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by
          have htu : t ≠ u := fun h ↦ hu (h ▸ ht)
          simp [htu]) }
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
    dsimp [e]
    change (if (∑ t : ↥(insert u s), f t) = a then (1 : ℝ) else 0) *
        ∏ t : ↥(insert u s), F t.1 (f t) =
      F u (f ⟨u, Finset.mem_insert_self u s⟩) *
        ((if (∑ t : ↥s, f ⟨t.1, Finset.mem_insert_of_mem t.2⟩) =
            a - f ⟨u, Finset.mem_insert_self u s⟩ then (1 : ℝ) else 0) *
          ∏ t : ↥s, F t.1 (f ⟨t.1, Finset.mem_insert_of_mem t.2⟩))
    have hsum : (∑ t : ↥(insert u s), f t) =
        f ⟨u, Finset.mem_insert_self u s⟩ + ∑ t : ↥s, f ⟨t.1, Finset.mem_insert_of_mem t.2⟩ := by
      have h1 : (∑ t : ↥(insert u s), f t) =
          ∑ x ∈ insert u s, if hx : x ∈ insert u s then f ⟨x, hx⟩ else 0 := by
        rw [← Finset.sum_coe_sort (insert u s)
          (fun x ↦ if hx : x ∈ insert u s then f ⟨x, hx⟩ else 0)]
        refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
        dsimp only
        rw [dite_eq_left hx]
      have h2 : (∑ t : ↥s, f ⟨t.1, Finset.mem_insert_of_mem t.2⟩) =
          ∑ x ∈ s, if hx : x ∈ insert u s then f ⟨x, hx⟩ else 0 := by
        rw [← Finset.sum_coe_sort s (fun x ↦ if hx : x ∈ insert u s then f ⟨x, hx⟩ else 0)]
        refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
        dsimp only
        rw [dite_eq_left (Finset.mem_insert_of_mem hx)]
      rw [h1, h2, Finset.sum_insert hu, dite_eq_left (Finset.mem_insert_self u s)]
    have hprod : (∏ t : ↥(insert u s), F t.1 (f t)) =
        F u (f ⟨u, Finset.mem_insert_self u s⟩) *
          ∏ t : ↥s, F t.1 (f ⟨t.1, Finset.mem_insert_of_mem t.2⟩) := by
      have h1 : (∏ t : ↥(insert u s), F t.1 (f t)) =
          ∏ x ∈ insert u s, if hx : x ∈ insert u s then F x (f ⟨x, hx⟩) else 1 := by
        rw [← Finset.prod_coe_sort (insert u s)
          (fun x ↦ if hx : x ∈ insert u s then F x (f ⟨x, hx⟩) else 1)]
        refine Finset.prod_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
        dsimp only
        rw [dite_eq_left hx]
      have h2 : (∏ t : ↥s, F t.1 (f ⟨t.1, Finset.mem_insert_of_mem t.2⟩)) =
          ∏ x ∈ s, if hx : x ∈ insert u s then F x (f ⟨x, hx⟩) else 1 := by
        rw [← Finset.prod_coe_sort s
          (fun x ↦ if hx : x ∈ insert u s then F x (f ⟨x, hx⟩) else 1)]
        refine Finset.prod_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
        dsimp only
        rw [dite_eq_left (Finset.mem_insert_of_mem hx)]
      rw [h1, h2, Finset.prod_insert hu, dite_eq_left (Finset.mem_insert_self u s)]
    have hcond : ((∑ t : ↥(insert u s), f t) = a) ↔
        ((∑ t : ↥s, f ⟨t.1, Finset.mem_insert_of_mem t.2⟩) =
          a - f ⟨u, Finset.mem_insert_self u s⟩) := by
      rw [hsum, eq_sub_iff_add_eq']
    rw [hprod]
    by_cases hc : (∑ t : ↥(insert u s), f t) = a
    · simp only [hc, ↓reduceIte, hcond.1 hc]
      ring
    · have hc2 : ¬(∑ t : ↥s, f ⟨t.1, Finset.mem_insert_of_mem t.2⟩) =
          a - f ⟨u, Finset.mem_insert_self u s⟩ := fun h ↦ hc (hcond.2 h)
      simp only [hc, ↓reduceIte, hc2]
      ring

end FinsetCircConv

/-- **Binary-parity-check QSPA check-node convolution theorem**: when row `i` of `H` has entries
`1` on `varNeighbors H i`,
`qspaCNUpdate H Q i j a` equals `(⨂_{t ∈ N_i \ {j}} Q_{it})(-a)`. -/
theorem qspaCNUpdate_eq_finsetCircConv_neg {M N q : ℕ} [NeZero q]
    (H : Matrix (Fin M) (Fin N) (ZMod q)) (Q : Fin M → Fin N → ZMod q → ℝ)
    (i : Fin M) (j : Fin N) (hj : j ∈ varNeighbors H i)
    (hbin : ∀ t ∈ varNeighbors H i, H i t = 1) (a : ZMod q) :
    qspaCNUpdate H Q i j a = finsetCircConv ((varNeighbors H i).erase j) (Q i) (-a) := by
  rw [qspaCNUpdate_def, finsetCircConv_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum : (∑ t : (varNeighbors H i).erase j, H i t.1 * s t) =
      ∑ t : (varNeighbors H i).erase j, s t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hbin t.1 (Finset.mem_of_mem_erase t.2), one_mul]
  simp only [hsum, hbin j hj, one_mul, add_eq_zero_iff_eq_neg]

end QSPAAndCircularConvolution

section SpatiallyCoupledLDPC

/-- Parameters `(d_v, d_c, L_p, N_p)` of a terminated protograph-based regular SC-LDPC ensemble
(`\label{sse:sc_ldpc}`, lines 794--801). -/
structure SCLDPCParams where
  /-- Variable-node degree `d_v ≥ 1`. -/
  d_v : ℕ
  /-- Check-node degree `d_c ≥ 1` of the underlying uncoupled regular LDPC ensemble. -/
  d_c : ℕ
  /-- Spatial coupling chain length `L_p ≥ 1`. -/
  L_p : ℕ
  /-- Lifting factor / variable nodes per spatial position `N_p ≥ 1`. -/
  N_p : ℕ
  /-- Positivity of variable-node degree. -/
  hd_v : 0 < d_v
  /-- Divisibility `d_v ∣ d_c` so `d_c / d_v` is an integer. -/
  hdvd_deg : d_v ∣ d_c
  /-- Positivity of chain length. -/
  hL_p : 0 < L_p
  /-- Positivity of lifting factor. -/
  hN_p : 0 < N_p
  /-- Divisibility `(d_c / d_v) ∣ N_p` so `(d_v / d_c) * N_p` is an integer. -/
  hdvd_lift : (d_c / d_v) ∣ N_p

/-- Protograph spatial incidence relation (`\label{sse:sc_ldpc}`, line 794): variable-node
position `i ∈ Fin L_p` connects to check-node positions `c ∈ Fin (L_p + d_v - 1)` satisfying
`i ≤ c < i + d_v`. -/
def scProtographAdj (d_v L_p : ℕ) (i : Fin L_p) (c : Fin (L_p + d_v - 1)) : Prop :=
  i.1 ≤ c.1 ∧ c.1 < i.1 + d_v

instance instDecidableScProtographAdj (d_v L_p : ℕ) (i : Fin L_p) (c : Fin (L_p + d_v - 1)) :
    Decidable (scProtographAdj d_v L_p i c) :=
  instDecidableAnd

/-- Every variable-node spatial position `i ∈ Fin L_p` connects to exactly `d_v` check-node
positions in the terminated SC-LDPC protograph. -/
theorem card_scProtograph_vn_neighbors {d_v L_p : ℕ} (hd_v : 0 < d_v) (i : Fin L_p) :
    #{c : Fin (L_p + d_v - 1) | scProtographAdj d_v L_p i c} = d_v := by
  have hi_lt := i.2
  have hbij :
      #{c : Fin (L_p + d_v - 1) | scProtographAdj d_v L_p i c} = (Finset.range d_v).card := by
    refine Finset.card_bij (fun c _ ↦ c.1 - i.1) (fun c hc ↦ ?_)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_) (fun offset hoff ↦ ?_)
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hc).2
      rw [Finset.mem_range]
      omega
    · have h1 := (Finset.mem_filter.1 hc₁).2.1
      have h2 := (Finset.mem_filter.1 hc₂).2.1
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at hoff
      refine ⟨⟨i.1 + offset, by omega⟩, ?_, by simp⟩
      simp [scProtographAdj, hoff]
  rw [hbij, Finset.card_range]

/-- Every interior check-node position `c` (`d_v - 1 ≤ c < L_p`) connects to `d_v` variable-node
positions `(c - d_v + 1, ..., c)` in the terminated SC-LDPC protograph. -/
theorem card_scProtograph_interior_cn_neighbors {d_v L_p : ℕ} (hd_v : 0 < d_v)
    (c : Fin (L_p + d_v - 1)) (hlow : d_v - 1 ≤ c.1) (hhigh : c.1 < L_p) :
    #{i : Fin L_p | scProtographAdj d_v L_p i c} = d_v := by
  have hbij : #{i : Fin L_p | scProtographAdj d_v L_p i c} = (Finset.range d_v).card := by
    refine Finset.card_bij (fun i _ ↦ c.1 - i.1) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_) (fun offset hoff ↦ ?_)
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
      rw [Finset.mem_range]
      omega
    · have h1 := (Finset.mem_filter.1 hi₁).2.1
      have h2 := (Finset.mem_filter.1 hi₂).2.1
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at hoff
      have hoff_le : offset ≤ c.1 := by omega
      refine ⟨⟨c.1 - offset, lt_of_le_of_lt (Nat.sub_le _ _) hhigh⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Nat.sub_le c.1 offset,
          lt_of_eq_of_lt (Nat.sub_add_cancel hoff_le).symm (Nat.add_lt_add_left hoff _)⟩⟩,
        Nat.sub_sub_self hoff_le⟩
  rw [hbij, Finset.card_range]

/-- Total number of variable nodes `N = L_p * N_p` in the lifted SC-LDPC Tanner graph
(`\label{sse:sc_ldpc}`, line 796). -/
def SCLDPCParams.totalVNs (p : SCLDPCParams) : ℕ :=
  p.L_p * p.N_p

/-- Total number of check nodes `M = (N_p / (d_c / d_v)) * (L_p + d_v - 1)` in the lifted
SC-LDPC Tanner graph (`\label{sse:sc_ldpc}`, line 796). -/
def SCLDPCParams.totalCNs (p : SCLDPCParams) : ℕ :=
  (p.N_p / (p.d_c / p.d_v)) * (p.L_p + p.d_v - 1)

/-- Design rate `R_SC = 1 - (d_v / d_c) * ((L_p + d_v - 1) / L_p)` of the terminated SC-LDPC
ensemble. -/
noncomputable def scDesignRate (d_v d_c L_p : ℕ) : ℝ :=
  1 - ((d_v : ℝ) / (d_c : ℝ)) * (((L_p + d_v - 1 : ℕ) : ℝ) / (L_p : ℝ))

/-- Definitional unfolding of `scDesignRate`. -/
lemma scDesignRate_def (d_v d_c L_p : ℕ) :
    scDesignRate d_v d_c L_p =
      1 - ((d_v : ℝ) / (d_c : ℝ)) * (((L_p + d_v - 1 : ℕ) : ℝ) / (L_p : ℝ)) :=
  rfl

/-- Algebraic forms of `scDesignRate`:
`R_SC = 1 - (d_v / d_c) * (1 + (d_v - 1) / L_p)` for `0 < d_v` and `0 < L_p`. -/
theorem scDesignRate_eq_one_sub_mul_one_add {d_v d_c L_p : ℕ} (hd_v : 0 < d_v) (hL_p : 0 < L_p) :
    scDesignRate d_v d_c L_p =
      1 - ((d_v : ℝ) / (d_c : ℝ)) * (1 + ((d_v - 1 : ℕ) : ℝ) / (L_p : ℝ)) := by
  have hL_ne : (L_p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL_p.ne'
  have hcast : ((L_p + d_v - 1 : ℕ) : ℝ) = (L_p : ℝ) + ((d_v - 1 : ℕ) : ℝ) := by
    have h1 : L_p + d_v - 1 = L_p + (d_v - 1) := by omega
    rw [h1, Nat.cast_add]
  rw [scDesignRate_def, hcast]
  field_simp [hL_ne]

/-- Compatibility of `1 - M / N` with `scDesignRate` for any `SCLDPCParams`. -/
theorem SCLDPCParams.one_sub_totalCNs_div_totalVNs (p : SCLDPCParams) :
    1 - (p.totalCNs : ℝ) / (p.totalVNs : ℝ) = scDesignRate p.d_v p.d_c p.L_p := by
  rcases Nat.eq_zero_or_pos p.d_c with hdc0 | hdc_pos
  · simp [SCLDPCParams.totalCNs, scDesignRate_def, hdc0]
  · have hd_v_ne : (p.d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.hd_v.ne'
    have hd_c_ne : (p.d_c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hdc_pos.ne'
    have hL_ne : (p.L_p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.hL_p.ne'
    have hN_ne : (p.N_p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.hN_p.ne'
    have hq : ((p.d_c / p.d_v : ℕ) : ℝ) = (p.d_c : ℝ) / (p.d_v : ℝ) :=
      Nat.cast_div p.hdvd_deg hd_v_ne
    have hquot : ((p.N_p / (p.d_c / p.d_v) : ℕ) : ℝ) =
        (p.N_p : ℝ) / ((p.d_c : ℝ) / (p.d_v : ℝ)) := by
      rw [Nat.cast_div p.hdvd_lift (hq ▸ div_ne_zero hd_c_ne hd_v_ne), hq]
    simp only [SCLDPCParams.totalCNs, SCLDPCParams.totalVNs, Nat.cast_mul, hquot, scDesignRate_def]
    field_simp [hd_v_ne, hd_c_ne, hL_ne, hN_ne]

/-- Asymptotic design rate limit (`\label{sse:sc_ldpc}`, line 802):
`scDesignRate d_v d_c L_p → 1 - d_v / d_c` as `L_p → ∞`. -/
theorem tendsto_scDesignRate {d_v d_c : ℕ} (hd_v : 0 < d_v) :
    Tendsto (fun L_p : ℕ ↦ scDesignRate d_v d_c L_p) atTop
      (nhds (1 - (d_v : ℝ) / (d_c : ℝ))) := by
  have hev : ∀ᶠ L_p : ℕ in atTop,
      scDesignRate d_v d_c L_p =
        1 - ((d_v : ℝ) / (d_c : ℝ)) * (1 + ((d_v - 1 : ℕ) : ℝ) / (L_p : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with L_p hL_p
    exact scDesignRate_eq_one_sub_mul_one_add hd_v hL_p
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun L_p : ℕ ↦ ((d_v - 1 : ℕ) : ℝ) / (L_p : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim' := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (d_v : ℝ) / (d_c : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hlim))
  simpa using hlim'

end SpatiallyCoupledLDPC

section CombinatorialExplosionAndLibrarySplitting

/-- Sharp non-asymptotic upper bound on the central binomial maximum information density: for `m
≥ 1` (`n = 2m, k = m`),
`log₂ binom(2m, m) < 2m - log₂ √(π m)`. -/
theorem logb_two_mul_choose_lt {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 ((2 * m).choose m) < 2 * (m : ℝ) - Real.logb 2 (Real.sqrt (Real.pi * m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * m) := Real.sqrt_pos.2 (mul_pos hpi_pos hm_pos)
  have hcb_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) :=
    Nat.cast_pos.2 ((2 * m).choose_pos (Nat.le_mul_of_pos_left m Nat.zero_lt_two))
  have hlt := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hm
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hcb_pos hlt
  have hfour : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
  rw [hfour, Real.logb_div (pow_ne_zero _ (by norm_num)) hsqrt_pos.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  simpa [mul_one, Nat.cast_mul, Nat.cast_ofNat] using hlog

/-- Sharp non-asymptotic lower bound on the central binomial maximum information density: for
every `m : ℕ` (`n = 2m, k = m`),
`2m - log₂ √(π (m + 1/2)) < log₂ binom(2m, m)`. -/
theorem lt_logb_two_mul_choose (m : ℕ) :
    2 * (m : ℝ) - Real.logb 2 (Real.sqrt (Real.pi * (m + 1 / 2))) <
      Real.logb 2 ((2 * m).choose m) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (m + 1 / 2)) :=
    Real.sqrt_pos.2 (mul_pos hpi_pos (by linarith))
  have hlt := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (pow_pos (by norm_num) m) hsqrt_pos) hlt
  have hfour : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
  rw [hfour, Real.logb_div (pow_ne_zero _ (by norm_num)) hsqrt_pos.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  simpa [mul_one, Nat.cast_mul, Nat.cast_ofNat] using hlog

/-- Asymptotic expansion:
`log₂ binom(2m, m) - (2m - log₂ √(π m)) → 0` as `m → ∞` (so `log₂ binom(n, n/2) =
n - log₂ √(n π / 2) + o(1)` for `n = 2m`). -/
theorem tendsto_logb_two_mul_choose_sub :
    Tendsto
      (fun m : ℕ ↦
        Real.logb 2 ((2 * m).choose m) - (2 * (m : ℝ) - Real.logb 2 (Real.sqrt (Real.pi * m))))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m : ℕ ↦
      Real.logb 2 (Real.sqrt (Real.pi * m)) - Real.logb 2 (Real.sqrt (Real.pi * (m + 1 / 2))))
      (h := fun _ : ℕ ↦ (0 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hrew : ∀ᶠ m : ℕ in atTop,
        Real.logb 2 (Real.sqrt (Real.pi * m)) - Real.logb 2 (Real.sqrt (Real.pi * (m + 1 / 2))) =
          (1 / 2 : ℝ) * Real.logb 2 ((m : ℝ) / ((m : ℝ) + 1 / 2)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hs1 : 0 < Real.sqrt (Real.pi * m) := Real.sqrt_pos.2 (mul_pos hpi_pos hm_pos)
      have hs2 : 0 < Real.sqrt (Real.pi * (m + 1 / 2)) :=
        Real.sqrt_pos.2 (mul_pos hpi_pos (by linarith))
      rw [← Real.logb_div hs1.ne' hs2.ne', ← Real.sqrt_div (mul_pos hpi_pos hm_pos).le,
        mul_div_mul_left _ _ hpi_pos.ne', Real.sqrt_eq_rpow,
        Real.logb, Real.log_rpow (div_pos hm_pos (by linarith)), Real.logb]
      ring
    rw [tendsto_congr' hrew]
    have hrat : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1 / 2)) atTop (nhds 1) := by
      have hrew2 : ∀ᶠ m : ℕ in atTop,
          (m : ℝ) / ((m : ℝ) + 1 / 2) = 1 / (1 + (1 / 2 : ℝ) / (m : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hm_ne]
      rw [tendsto_congr' hrew2]
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 / 2 : ℝ) / (m : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      simpa using h1.inv₀ one_ne_zero
    have hlog_lim : Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) / ((m : ℝ) + 1 / 2))) atTop
        (nhds (Real.logb 2 1)) :=
      Filter.Tendsto.comp (@Real.continuousAt_logb 2 1 (by norm_num)) hrat
    simpa [Real.logb_one] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_lim
  · filter_upwards [eventually_ge_atTop 1] with m _
    linarith [lt_logb_two_mul_choose m]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    linarith [logb_two_mul_choose_lt hm]

/-- Library-splitting symbol type (`\label{sse:explosion}`, line 831): splitting a library of
`n = a * n_tilde` motifs into `a` groups of size `n_tilde` and choosing `k_tilde` motifs within
each group yields an `a`-tuple of `CombinatorialSymbol (Fin n_tilde) k_tilde`. -/
abbrev SplitSymbol (a n_tilde k_tilde : ℕ) : Type :=
  Fin a → CombinatorialSymbol (Fin n_tilde) k_tilde

/-- Alphabet size of the library-splitting scheme:
`|X_split| = binom(n_tilde, k_tilde) ^ a`. -/
theorem card_splitSymbol (a n_tilde k_tilde : ℕ) :
    Fintype.card (SplitSymbol a n_tilde k_tilde) = (n_tilde.choose k_tilde) ^ a := by
  rw [Fintype.card_fun, card_combinatorialSymbol, Fintype.card_fin, Fintype.card_fin]

/-- Linear growth of maximum information density under library splitting: for `0 < n_tilde` and
`k_tilde ≤ n_tilde`,
`log₂ |X_split| = n * (log₂ binom(n_tilde, k_tilde) / n_tilde)` where `n = a * n_tilde`. -/
theorem logb_card_splitSymbol {a n_tilde k_tilde : ℕ}
    (hn : 0 < n_tilde) (hk : k_tilde ≤ n_tilde) :
    Real.logb 2 (Fintype.card (SplitSymbol a n_tilde k_tilde)) =
      ((a * n_tilde : ℕ) : ℝ) * (Real.logb 2 (n_tilde.choose k_tilde) / (n_tilde : ℝ)) := by
  have hn_ne : (n_tilde : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hch_ne : (n_tilde.choose k_tilde : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [card_splitSymbol, Nat.cast_pow, Real.logb_pow, Nat.cast_mul]
  field_simp [hn_ne]

/-- Capacity formula of the `a`-group library-splitting scheme over the interference-free Coupon
Collector Channel:
`C_{a × CC} = a * ∑ r = 1..R, C_CC(n_tilde, k_tilde, r) * binom(R, r) * (1/a)^r *
(1 - 1/a)^(R - r)`. (Note: the source equation `\label{eq:capacity_splits}` contains a dummy-index
misprint writing `\binom{R}{i}` inside the sum over `r = 1, \dots, R`; the intended binomial
coefficient is `\binom{R}{r}`.) -/
noncomputable def splitChannelCapacity (a n_tilde k_tilde R : ℕ) : ℝ :=
  (a : ℝ) *
    ∑ r ∈ Finset.Icc 1 R,
      ccCapacityFormula n_tilde k_tilde r * (R.choose r : ℝ) *
        (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r)

/-- Definitional unfolding of `splitChannelCapacity`. -/
lemma splitChannelCapacity_def (a n_tilde k_tilde R : ℕ) :
    splitChannelCapacity a n_tilde k_tilde R =
      (a : ℝ) *
        ∑ r ∈ Finset.Icc 1 R,
          ccCapacityFormula n_tilde k_tilde r * (R.choose r : ℝ) *
            (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) :=
  rfl

end CombinatorialExplosionAndLibrarySplitting

section RunningExampleWitnesses

/-- Concrete intended-domain verification of the paper's running examples:
1. HelixWorks library `(n = 8, k = 4)` has `binom(8, 4) = 70` symbols and largest prime
   `q = 67 < 70` (`Nat.Prime 67`).
2. For `(n = 8, k = 4, R = 6)`, `0 < C_NBEC(8, 4, 6) < C_CC(8, 4, 6)`.
3. The simulated SC-LDPC ensemble `(d_v = 4, d_c = 12, L_p = 50, N_p = 1002)` has `N = 50100`
   variable nodes, `M = 17702` check nodes, and design rate `R_SC = 97 / 150`.
4. Splitting `(n = 80, k = 40)` into `a = 10` groups of `(n_tilde = 8, k_tilde = 4)` strictly
   reduces the alphabet cardinality from `binom(80, 40)` to `70 ^ 10`. -/
theorem runningExampleWitnesses :
    (Nat.choose 8 4 = 70 ∧ Nat.Prime 67 ∧ 67 ≤ Nat.choose 8 4) ∧
    (0 < nbecCapacityFormula 8 4 6 ∧ nbecCapacityFormula 8 4 6 < ccCapacityFormula 8 4 6) ∧
    (let p : SCLDPCParams :=
      { d_v := 4, d_c := 12, L_p := 50, N_p := 1002
        hd_v := by decide, hdvd_deg := by decide, hL_p := by decide, hN_p := by decide
        hdvd_lift := by decide }
     p.totalVNs = 50100 ∧ p.totalCNs = 17702 ∧ scDesignRate 4 12 50 = 97 / 150) ∧
    (Fintype.card (SplitSymbol 10 8 4) = 70 ^ 10 ∧ 70 ^ 10 < Nat.choose 80 40) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨?_, ?_⟩, ⟨by decide, by decide, ?_⟩, ?_⟩
  · rw [nbecCapacityFormula_def, couponCollectorCDF_def]
    have hlog : 0 < Real.logb 2 ((8 : ℕ).choose 4) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_cast)
    have hst : 0 < (6 : ℕ).stirlingSecond 4 := by decide
    positivity
  · exact nbecCapacityFormula_lt_ccCapacityFormula (by decide) (by decide) (by decide)
  · rw [scDesignRate_def]
    norm_num
  · rw [card_splitSymbol]
    decide

end RunningExampleWitnesses

end Papers.arxiv_2406_04141

end
