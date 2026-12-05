module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2403_16344.GraphReduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong NP-Hardness of Short-Term Sum-Percentile Rate Optimization (Theorem 1)

Formalizes Section IV-A Theorem 1 and the complexity-theoretic
conclusion of Appendix A of `arXiv:2403.16344v1` under standard
Lean axioms:

1. **Unary-encoded short-term SLqP decision problem**: defines `ShortTermSLqPInstance` on genuine
   multiuser interference parameters (user count $K$, non-negative integer squared channel gains
   $G_{j \to k} = |h_{j \to k}|^2$, AWGN noise variance $\sigma^2$, per-link power budget
   $P_{\max}$, and rational target rate threshold $\tau = \tau_{\mathrm{num}} / \tau_{\mathrm{den}}$
   in unary) together with its injective unary encoding `encodeShortTermSLqPUnary` and the decision
   languages `shortTermSLqPUnaryLanguage` and `shortTermSLqPNonMinUnaryLanguage` ($K_q > 1$).
2. **Exact unary reduction for all real percentiles $q \in (0, 100]$**: constructs
   `independentSetToShortTermSLqPReal` via `graphChannel` at noise scale $L = n + 1$ and rational
   threshold $\tau = k / (n + 2)$, proving $K_q > 1$, polynomial unary encoding length, and exact
   membership equivalence with `Computability.independentSetLanguage` for all real $q \in (0, 100]$.
3. **Uniform Turing-machine Karp reduction and strong $\mathrm{NP}$-hardness**: proves that for
   every fixed rational percentile $q \in \mathbb{Q} \cap (0, 100]$, the reduction is computable in
   polynomial time on `Turing.FinTM2` (`Computability.ComputableInPolyTime`), establishing
   polynomial-time many-one reducibility from `Computability.independentSetLanguage` and
   `Computability.threeSATLanguage` and unconditional strong $\mathrm{NP}$-hardness
   (`Computability.IsNPHard` under unary parameter encoding) of both
   `shortTermSLqPUnaryLanguage (q : ℝ)` and `shortTermSLqPNonMinUnaryLanguage (q : ℝ)`.

## Main declarations

- **Carrier, unary encoding, and decision languages**:
  `Papers.arxiv_2403_16344.ShortTermSLqPInstance`,
  `Papers.arxiv_2403_16344.ShortTermSLqPInstance.channel`,
  `Papers.arxiv_2403_16344.ShortTermSLqPInstance.threshold`,
  `Papers.arxiv_2403_16344.shortTermGainBits`,
  `Papers.arxiv_2403_16344.encodeShortTermSLqPUnary`,
  `Papers.arxiv_2403_16344.length_encodeShortTermSLqPUnary`,
  `Papers.arxiv_2403_16344.encodeShortTermSLqPUnary_injective`,
  `Papers.arxiv_2403_16344.shortTermSLqPUnaryLanguage`,
  `Papers.arxiv_2403_16344.shortTermSLqPNonMinUnaryLanguage`.
- **Graph-to-channel decision reduction (real and rational $q \in (0, 100]$)**:
  `Papers.arxiv_2403_16344.independentSetToShortTermSLqPReal`,
  `Papers.arxiv_2403_16344.one_lt_percentileNum_independentSetToShortTermSLqPReal`,
  `Papers.arxiv_2403_16344.independentSetToShortTermSLqPReal_mem_nonMin_iff`,
  `Papers.arxiv_2403_16344.independentSetToShortTermSLqPReal_mem_iff`,
  `Papers.arxiv_2403_16344.exists_poly_bound_independentSetToShortTermSLqPReal`,
  `Papers.arxiv_2403_16344.independentSetToShortTermSLqP`,
  `Papers.arxiv_2403_16344.computableInPolyTime_independentSetToShortTermSLqP`.
- **Theorem 1 (Strong $\mathrm{NP}$-hardness) and non-vacuity witnesses**:
  `Papers.arxiv_2403_16344.polyTimeManyOneReducible_independentSet_shortTermSLqPNonMinUnary`,
  `Papers.arxiv_2403_16344.polyTimeManyOneReducible_independentSet_shortTermSLqPUnary`,
  `Papers.arxiv_2403_16344.polyTimeManyOneReducible_threeSAT_shortTermSLqPNonMinUnary`,
  `Papers.arxiv_2403_16344.polyTimeManyOneReducible_threeSAT_shortTermSLqPUnary`,
  `Papers.arxiv_2403_16344.shortTermSLqPNonMinUnaryLanguage_isNPHard`,
  `Papers.arxiv_2403_16344.shortTermSLqPUnaryLanguage_isNPHard`,
  `Papers.arxiv_2403_16344.exists_mem_and_not_mem_shortTermSLqPNonMinUnaryLanguage`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section IV-A, lines
  513–522, and Appendix A, lines 889–991): `\label{NP_hard_theorem}` and
  `\label{NP_hardness_proof}`.

## Formalization Notes

None beyond the Appendix A intermediate Hessian and bound items documented and repaired in
`Papers.arxiv_2403_16344.GraphReduction`.
-/

public section

namespace Papers.arxiv_2403_16344

open Computability

/-! ### 1. Unary-Encoded Short-Term SLqP Decision Carrier and Languages -/

/-- Numerical decision instance of the short-term interference-limited SLqP power-control program
(`bare_jrnl.tex`, Problem `\label{SPR_problem_shortterm}`), specifying user count $K$, integer
squared channel gains $G_{j \to k} = |h_{j \to k}|^2$, integer AWGN noise variance $\sigma^2$,
integer per-link power budget $P_{\max}$, and rational target SLqP rate threshold
$\tau = \mathrm{threshNum} / \mathrm{threshDen}$. -/
structure ShortTermSLqPInstance where
  /-- Number of interfering transmitter-receiver pairs $K$. -/
  numUsers : ℕ
  /-- Non-negative integer squared channel gain matrix $G_{j \to k} = |h_{j \to k}|^2$. -/
  gain : Fin numUsers → Fin numUsers → ℕ
  /-- Receiver AWGN noise variance $\sigma^2$. -/
  noiseVar : ℕ
  /-- Maximum per-link transmit power $P_{\max}$. -/
  maxPower : ℕ
  /-- Numerator of the target SLqP rate threshold $\tau$. -/
  threshNum : ℕ
  /-- Denominator of the target SLqP rate threshold $\tau$. -/
  threshDen : ℕ

/-- Complex $K \times K$ channel matrix $h_{j \to k} = \sqrt{G_{j \to k}}$ associated with
`inst : ShortTermSLqPInstance`, satisfying $|h_{j \to k}|^2 = G_{j \to k}$. -/
noncomputable def ShortTermSLqPInstance.channel (inst : ShortTermSLqPInstance)
    (j k : Fin inst.numUsers) : ℂ :=
  ((Real.sqrt (inst.gain j k : ℝ) : ℝ) : ℂ)

lemma ShortTermSLqPInstance.channel_def (inst : ShortTermSLqPInstance) :
    inst.channel = fun j k ↦ ((Real.sqrt (inst.gain j k : ℝ) : ℝ) : ℂ) := by rfl

@[simp]
theorem ShortTermSLqPInstance.channel_apply (inst : ShortTermSLqPInstance)
    (j k : Fin inst.numUsers) :
    inst.channel j k = ((Real.sqrt (inst.gain j k : ℝ) : ℝ) : ℂ) := by rfl

/-- Squared complex modulus $|h_{j \to k}|^2 = G_{j \to k}$ of `inst.channel j k`. -/
theorem ShortTermSLqPInstance.norm_sq_channel (inst : ShortTermSLqPInstance)
    (j k : Fin inst.numUsers) :
    ‖inst.channel j k‖ ^ 2 = (inst.gain j k : ℝ) := by
  rw [ShortTermSLqPInstance.channel_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Rational target SLqP rate threshold $\tau = \mathrm{threshNum} / \mathrm{threshDen}$
of `inst : ShortTermSLqPInstance`. -/
noncomputable def ShortTermSLqPInstance.threshold (inst : ShortTermSLqPInstance) : ℝ :=
  (inst.threshNum : ℝ) / (inst.threshDen : ℝ)

lemma ShortTermSLqPInstance.threshold_def (inst : ShortTermSLqPInstance) :
    inst.threshold = (inst.threshNum : ℝ) / (inst.threshDen : ℝ) := by rfl

@[simp]
theorem ShortTermSLqPInstance.threshold_apply (inst : ShortTermSLqPInstance) :
    inst.threshold = (inst.threshNum : ℝ) / (inst.threshDen : ℝ) := by rfl

/-- Self-delimiting unary bit-list encoding of the $K \times K$ gain matrix of
`inst : ShortTermSLqPInstance` in row-major order, encoding each entry $g$ as $1^g 0$. -/
def shortTermGainBits (inst : ShortTermSLqPInstance) : List Bool :=
  (List.finRange inst.numUsers).flatMap fun j ↦
    (List.finRange inst.numUsers).flatMap fun k ↦
      List.replicate (inst.gain j k) true ++ [false]

lemma shortTermGainBits_def (inst : ShortTermSLqPInstance) :
    shortTermGainBits inst =
      (List.finRange inst.numUsers).flatMap fun j ↦
        (List.finRange inst.numUsers).flatMap fun k ↦
          List.replicate (inst.gain j k) true ++ [false] := by rfl

/-- Finite tape alphabet for the canonical unary encoding of `ShortTermSLqPInstance`. -/
abbrev ShortTermUnaryAlphabet : Type :=
  (((Unit ⊕ Bool) ⊕ (Unit ⊕ Unit)) ⊕ (Unit ⊕ Unit))

private noncomputable def rawShortTermUnaryEnc :
    (((ℕ × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ)) → List ShortTermUnaryAlphabet :=
  encodeProdList
    (encodeProdList
      (encodeProdList unaryUnit (id : List Bool → List Bool))
      (encodeProdList unaryUnit unaryUnit))
    (encodeProdList unaryUnit unaryUnit)

/-- Canonical unary encoding of `ShortTermSLqPInstance` over a finite alphabet, encoding the user
count $K$, every channel gain $G_{j \to k}$, the noise variance $\sigma^2$, the power budget
$P_{\max}$, and the threshold numerator and denominator in unary. -/
noncomputable def encodeShortTermSLqPUnary (inst : ShortTermSLqPInstance) :
    List ShortTermUnaryAlphabet :=
  rawShortTermUnaryEnc
    (((inst.numUsers, shortTermGainBits inst), (inst.noiseVar, inst.maxPower)),
      (inst.threshNum, inst.threshDen))

lemma encodeShortTermSLqPUnary_def (inst : ShortTermSLqPInstance) :
    encodeShortTermSLqPUnary inst =
      encodeProdList
        (encodeProdList
          (encodeProdList unaryUnit (id : List Bool → List Bool))
          (encodeProdList unaryUnit unaryUnit))
        (encodeProdList unaryUnit unaryUnit)
        (((inst.numUsers, shortTermGainBits inst), (inst.noiseVar, inst.maxPower)),
          (inst.threshNum, inst.threshDen)) := by rfl

private lemma sum_map_finRange : ∀ (n : ℕ) (g : Fin n → ℕ),
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      sum_map_finRange n (g ∘ Fin.succ), Fin.sum_univ_succ]
    rfl

private lemma length_shortTermGainBits (inst : ShortTermSLqPInstance) :
    (shortTermGainBits inst).length =
      inst.numUsers * inst.numUsers + ∑ j, ∑ k, inst.gain j k := by
  rw [shortTermGainBits_def, List.length_flatMap, sum_map_finRange]
  have hrow : ∀ j : Fin inst.numUsers,
      (((List.finRange inst.numUsers).flatMap fun k ↦
        List.replicate (inst.gain j k) true ++ [false]).length) =
      inst.numUsers + ∑ k, inst.gain j k := fun j ↦ by
    rw [List.length_flatMap, sum_map_finRange]
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    omega
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Exact unary encoding length of `inst : ShortTermSLqPInstance`, equal to the sum of the unary
magnitudes of all numerical parameters plus $K^2$ entry delimiters. -/
theorem length_encodeShortTermSLqPUnary (inst : ShortTermSLqPInstance) :
    (encodeShortTermSLqPUnary inst).length =
      inst.numUsers + (inst.numUsers * inst.numUsers + ∑ j, ∑ k, inst.gain j k) +
        inst.noiseVar + inst.maxPower + inst.threshNum + inst.threshDen := by
  simp only [encodeShortTermSLqPUnary_def, encodeProdList_apply, List.length_append,
    List.length_map, length_unaryUnit, id_eq, length_shortTermGainBits]
  omega

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hR : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (ha hL) (hb hR)

private lemma unaryUnit_injective : Function.Injective unaryUnit := fun a b h ↦ by
  have hlen := congrArg List.length h
  simpa [length_unaryUnit] using hlen

private lemma replicate_true_append_false_inj : ∀ (g₁ g₂ : ℕ) (r₁ r₂ : List Bool),
    List.replicate g₁ true ++ (false :: r₁) = List.replicate g₂ true ++ (false :: r₂) →
      g₁ = g₂ ∧ r₁ = r₂
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | g₁ + 1, g₂ + 1, r₁, r₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hg, hr⟩ := replicate_true_append_false_inj g₁ g₂ r₁ r₂ h
    exact ⟨congrArg Nat.succ hg, hr⟩

private def unaryChunks (L : List ℕ) : List Bool :=
  L.flatMap fun g ↦ List.replicate g true ++ [false]

private lemma unaryChunks_injective : ∀ (L₁ L₂ : List ℕ),
    unaryChunks L₁ = unaryChunks L₂ → L₁ = L₂
  | [], [], _ => rfl
  | [], g₂ :: t₂, h => by
    have hlen := congrArg List.length h
    simp [unaryChunks] at hlen
  | g₁ :: t₁, [], h => by
    have hlen := congrArg List.length h
    simp [unaryChunks] at hlen
  | g₁ :: t₁, g₂ :: t₂, h => by
    simp only [unaryChunks, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨hg, hr⟩ := replicate_true_append_false_inj g₁ g₂ _ _ h
    exact List.cons_eq_cons.mpr ⟨hg, unaryChunks_injective t₁ t₂ hr⟩

private def gainList (K : ℕ) (G : Fin K → Fin K → ℕ) : List ℕ :=
  (List.finRange K).flatMap fun j ↦ (List.finRange K).map fun k ↦ G j k

private lemma shortTermGainBits_eq_unaryChunks (inst : ShortTermSLqPInstance) :
    shortTermGainBits inst = unaryChunks (gainList inst.numUsers inst.gain) := by
  rw [shortTermGainBits_def, unaryChunks, gainList, List.flatMap_assoc]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [List.flatMap_map]

private lemma getElem?_flatMap_const_nat {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_nat hf as k j hj

private lemma gainList_injective {K : ℕ} {G₁ G₂ : Fin K → Fin K → ℕ}
    (h : gainList K G₁ = gainList K G₂) : G₁ = G₂ := by
  funext j k
  have h₁ : (gainList K G₁)[j.1 * K + k.1]? = some (G₁ j k) := by
    rw [gainList, getElem?_flatMap_const_nat (m := K) (fun _ ↦ by simp) _ j.1 k.1 k.2]
    simp [j.2, k.2]
  have h₂ : (gainList K G₂)[j.1 * K + k.1]? = some (G₂ j k) := by
    rw [gainList, getElem?_flatMap_const_nat (m := K) (fun _ ↦ by simp) _ j.1 k.1 k.2]
    simp [j.2, k.2]
  exact Option.some.inj (h₁.symm.trans (h ▸ h₂))

/-- `encodeShortTermSLqPUnary` is injective on `ShortTermSLqPInstance`. -/
theorem encodeShortTermSLqPUnary_injective : Function.Injective encodeShortTermSLqPUnary := by
  have hraw_inj : Function.Injective rawShortTermUnaryEnc :=
    encodeProdList_injective
      (encodeProdList_injective
        (encodeProdList_injective unaryUnit_injective Function.injective_id)
        (encodeProdList_injective unaryUnit_injective unaryUnit_injective))
      (encodeProdList_injective unaryUnit_injective unaryUnit_injective)
  intro inst₁ inst₂ h
  have htup := hraw_inj h
  rcases inst₁ with ⟨K₁, G₁, σ₁, P₁, tn₁, td₁⟩
  rcases inst₂ with ⟨K₂, G₂, σ₂, P₂, tn₂, td₂⟩
  simp only [Prod.mk.injEq] at htup
  rcases htup with ⟨⟨⟨hK, hbits⟩, ⟨hσ, hP⟩⟩, ⟨htn, htd⟩⟩
  subst hK hσ hP htn htd
  rw [shortTermGainBits_eq_unaryChunks, shortTermGainBits_eq_unaryChunks] at hbits
  have hG := gainList_injective (unaryChunks_injective _ _ hbits)
  subst hG
  rfl

/-- Decision language of the short-term SLqP power-control optimization problem (Problem (13))
at percentile $q$: well-formed instances ($K \ge 1$,
$\sigma^2 \ge 1$, $\mathrm{threshDen} \ge 1$) for which some feasible power allocation
$p \in [0, P_{\max}]^K$ achieves SLqP rate $f_{K_q}(r(p)) \ge \tau$. -/
def shortTermSLqPUnaryLanguage (q : ℝ) : Set ShortTermSLqPInstance :=
  {inst : ShortTermSLqPInstance | 1 ≤ inst.numUsers ∧ 1 ≤ inst.noiseVar ∧ 1 ≤ inst.threshDen ∧
    ∃ p ∈ shortTermFeasibleSet inst.numUsers (inst.maxPower : ℝ),
      inst.threshold ≤
        shortTermSLqPObj (percentileNum inst.numUsers q) inst.channel (inst.noiseVar : ℝ) p}

lemma shortTermSLqPUnaryLanguage_def (q : ℝ) :
    shortTermSLqPUnaryLanguage q =
      {inst : ShortTermSLqPInstance | 1 ≤ inst.numUsers ∧ 1 ≤ inst.noiseVar ∧ 1 ≤ inst.threshDen ∧
        ∃ p ∈ shortTermFeasibleSet inst.numUsers (inst.maxPower : ℝ),
          inst.threshold ≤
            shortTermSLqPObj (percentileNum inst.numUsers q) inst.channel (inst.noiseVar : ℝ) p} :=
  by rfl

@[simp]
theorem mem_shortTermSLqPUnaryLanguage_iff {q : ℝ} {inst : ShortTermSLqPInstance} :
    inst ∈ shortTermSLqPUnaryLanguage q ↔
      1 ≤ inst.numUsers ∧ 1 ≤ inst.noiseVar ∧ 1 ≤ inst.threshDen ∧
        ∃ p ∈ shortTermFeasibleSet inst.numUsers (inst.maxPower : ℝ),
          inst.threshold ≤
            shortTermSLqPObj (percentileNum inst.numUsers q) inst.channel (inst.noiseVar : ℝ) p :=
  by rfl

/-- Non-minimum-percentile ($K_q > 1$) short-term SLqP decision language at percentile $q$,
matching the explicit $K_q > 1$ condition in Theorem 1. -/
def shortTermSLqPNonMinUnaryLanguage (q : ℝ) : Set ShortTermSLqPInstance :=
  {inst : ShortTermSLqPInstance |
    inst ∈ shortTermSLqPUnaryLanguage q ∧ 1 < percentileNum inst.numUsers q}

lemma shortTermSLqPNonMinUnaryLanguage_def (q : ℝ) :
    shortTermSLqPNonMinUnaryLanguage q =
      {inst : ShortTermSLqPInstance |
        inst ∈ shortTermSLqPUnaryLanguage q ∧ 1 < percentileNum inst.numUsers q} :=
  by rfl

@[simp]
theorem mem_shortTermSLqPNonMinUnaryLanguage_iff {q : ℝ} {inst : ShortTermSLqPInstance} :
    inst ∈ shortTermSLqPNonMinUnaryLanguage q ↔
      inst ∈ shortTermSLqPUnaryLanguage q ∧ 1 < percentileNum inst.numUsers q :=
  by rfl

/-! ### 2. Exact Unary Reduction for All Real Percentiles $q \in (0, 100]$ -/

private def unitDiagSLqPInstance (K tn : ℕ) : ShortTermSLqPInstance where
  numUsers := K
  gain := fun j k ↦ if j = k then 1 else 0
  noiseVar := 1
  maxPower := 1
  threshNum := tn
  threshDen := 1

private noncomputable def graphSLqPInstance (K n k : ℕ) (H : SimpleGraph (Fin n)) :
    ShortTermSLqPInstance where
  numUsers := K
  gain := fun j k_col ↦
    if j = k_col then 1
    else if hjk : K - n ≤ j.val ∧ K - n ≤ k_col.val then
      let _ := Classical.decRel H.Adj
      if H.Adj ⟨j.val - (K - n), by omega⟩ ⟨k_col.val - (K - n), by omega⟩ then
        (n + 1) * (n * n)
      else 0
    else 0
  noiseVar := n + 1
  maxPower := 1
  threshNum := k
  threshDen := n + 2

/-- Graph-to-channel reduction mapping an `IndependentSetInstance` $(H, k)$ on $n$ vertices to a
unary-encoded `ShortTermSLqPInstance` at any real percentile $q \in (0, 100]$ with noise scale
$L = n + 1$ and rational rate threshold $\tau = k / (n + 2)$. -/
noncomputable def independentSetToShortTermSLqPReal (q : ℝ) (I : IndependentSetInstance) :
    ShortTermSLqPInstance :=
  let n := I.1.1
  let H := I.1.2
  let k := I.2
  let K₂ := ⌊200 / q⌋₊
  if k = 0 ∨ (k ≤ n ∧ n < 2) then
    unitDiagSLqPInstance K₂ 0
  else if n < k then
    unitDiagSLqPInstance K₂ 3
  else
    graphSLqPInstance ⌊100 * (n : ℝ) / q⌋₊ n k H

private lemma channel_unitDiagSLqPInstance (K tn : ℕ) :
    (unitDiagSLqPInstance K tn).channel = unitDiagChannel K := by
  ext j k
  rw [ShortTermSLqPInstance.channel_apply]
  dsimp only [unitDiagSLqPInstance] at j k ⊢
  rw [unitDiagChannel_def]
  by_cases hjk : j = k <;> simp [hjk]

private lemma channel_graphSLqPInstance (K n k : ℕ) (H : SimpleGraph (Fin n)) :
    (graphSLqPInstance K n k H).channel = graphChannel K H ((n + 1 : ℕ) : ℝ) := by
  classical
  ext j k_col
  rw [ShortTermSLqPInstance.channel_apply]
  dsimp only [graphSLqPInstance] at j k_col ⊢
  rw [graphChannel_def]
  split_ifs with hjk hrange hadj
  · simp
  · push_cast
    rw [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      Real.sqrt_sq (Nat.cast_nonneg n), Complex.ofReal_mul, Complex.ofReal_natCast]
  · simp
  · simp

private lemma slqp_le_card_mul_bound {K m : ℕ} (hm : m ≤ K) {r : Fin K → ℝ} {B : ℝ}
    (hr : ∀ u, r u ≤ B) : slqp m r ≤ (m : ℝ) * B := by
  obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hm r
  rw [← hSsum]
  calc
    ∑ i ∈ S, r i ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ ↦ hr i
    _ = (m : ℝ) * B := by simp [Finset.sum_const, hScard, nsmul_eq_mul]

private lemma unitDiagSLqPInstance_zero_mem {q : ℝ} (hq0 : 0 < q) (hq100 : q ≤ 100) :
    unitDiagSLqPInstance ⌊200 / q⌋₊ 0 ∈ shortTermSLqPNonMinUnaryLanguage q := by
  have hw := percentileNum_floor_witness (n := 2) (by omega) hq0 hq100
  rw [show (100 : ℝ) * ((2 : ℕ) : ℝ) = 200 by norm_num] at hw
  obtain ⟨h2K, hperc⟩ := hw
  rw [mem_shortTermSLqPNonMinUnaryLanguage_iff, mem_shortTermSLqPUnaryLanguage_iff,
    ShortTermSLqPInstance.threshold_apply, channel_unitDiagSLqPInstance]
  dsimp only [unitDiagSLqPInstance]
  refine ⟨⟨by omega, le_rfl, le_rfl, 0,
    mem_shortTermFeasibleSet_iff.mpr fun _ ↦ by simp, ?_⟩, by omega⟩
  have hr0 : interfRate (unitDiagChannel ⌊200 / q⌋₊) (1 : ℝ) 0 = 0 := by
    ext u; rw [interfRate_unitDiagChannel]; simp
  rw [shortTermSLqPObj_apply, Nat.cast_one, hr0, hperc]
  obtain ⟨S, _, hSsum⟩ := exists_subset_sum_eq_slqp h2K (0 : Fin ⌊200 / q⌋₊ → ℝ)
  rw [← hSsum]; simp

private lemma unitDiagSLqPInstance_three_not_mem {q : ℝ} (hq0 : 0 < q) (hq100 : q ≤ 100) :
    unitDiagSLqPInstance ⌊200 / q⌋₊ 3 ∉ shortTermSLqPUnaryLanguage q := by
  have hw := percentileNum_floor_witness (n := 2) (by omega) hq0 hq100
  rw [show (100 : ℝ) * ((2 : ℕ) : ℝ) = 200 by norm_num] at hw
  obtain ⟨h2K, hperc⟩ := hw
  rw [mem_shortTermSLqPUnaryLanguage_iff, ShortTermSLqPInstance.threshold_apply,
    channel_unitDiagSLqPInstance]
  dsimp only [unitDiagSLqPInstance]
  rintro ⟨_, _, _, p, hp, hge⟩
  rw [Nat.cast_one] at hp
  rw [hperc, Nat.cast_one, shortTermSLqPObj_apply] at hge
  have hrate_le : ∀ u : Fin ⌊200 / q⌋₊,
      interfRate (unitDiagChannel ⌊200 / q⌋₊) 1 p u ≤ 1 := fun u ↦ by
    have hpu := mem_shortTermFeasibleSet_iff.mp hp u
    rw [interfRate_unitDiagChannel, div_one]
    have hlog2 : Real.log (1 + p u) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) (by linarith)
    linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
  have hslqp_le := slqp_le_card_mul_bound h2K hrate_le
  norm_num at hge hslqp_le
  linarith

/-- Every instance produced by `independentSetToShortTermSLqPReal q` for $q \in (0, 100]$ lies in
the non-minimum percentile regime $K_q > 1$. -/
theorem one_lt_percentileNum_independentSetToShortTermSLqPReal {q : ℝ} (hq0 : 0 < q)
    (hq100 : q ≤ 100) (I : IndependentSetInstance) :
    1 < percentileNum (independentSetToShortTermSLqPReal q I).numUsers q := by
  have hw2 := percentileNum_floor_witness (n := 2) (by omega) hq0 hq100
  rw [show (100 : ℝ) * ((2 : ℕ) : ℝ) = 200 by norm_num] at hw2
  dsimp only [independentSetToShortTermSLqPReal]
  split_ifs with h1 h2
  · dsimp [unitDiagSLqPInstance]; omega
  · dsimp [unitDiagSLqPInstance]; omega
  · have hn2 : 2 ≤ I.1.1 := by omega
    obtain ⟨_, hperc⟩ := percentileNum_floor_witness (n := I.1.1) (by omega) hq0 hq100
    dsimp [graphSLqPInstance]; omega

private lemma rat_threshold_iff_le_indepNum {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (H : SimpleGraph (Fin n)) :
    ((k : ℝ) / ((n + 2 : ℕ) : ℝ) ≤
        (H.indepNum : ℝ) * Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ))) ↔
      k ≤ H.indepNum := by
  set L : ℝ := ((n + 1 : ℕ) : ℝ)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL1 : L + 1 = ((n + 2 : ℕ) : ℝ) := by dsimp [L]; push_cast; ring
  have hlog_lb : 1 / (L + 1) ≤ Real.log (1 + 1 / L) := by
    have h := Real.log_le_sub_one_of_pos (x := L / (L + 1)) (by positivity)
    have hinv : L / (L + 1) = (1 + 1 / L)⁻¹ := by field_simp [hL_pos.ne']
    rw [hinv, Real.log_inv] at h
    have hsub : (1 + 1 / L)⁻¹ - 1 = -(1 / (L + 1)) := by
      rw [← hinv]; field_simp [(by positivity : L + 1 ≠ 0)]; ring
    linarith
  have hlog_ub : Real.log (1 + 1 / L) ≤ 1 / L := by
    linarith [Real.log_le_sub_one_of_pos (x := 1 + 1 / L) (by positivity)]
  constructor
  · intro hge
    by_contra hlt
    have hle_pred : H.indepNum ≤ k - 1 := by omega
    have hcast_pred : (H.indepNum : ℝ) ≤ (k : ℝ) - 1 := by
      have h1 : (H.indepNum : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle_pred
      rwa [Nat.cast_sub hk1, Nat.cast_one] at h1
    have hlog_nn : 0 ≤ Real.log (1 + 1 / L) := le_trans (by positivity) hlog_lb
    have hub1 : (H.indepNum : ℝ) * Real.log (1 + 1 / L) ≤ ((k : ℝ) - 1) * (1 / L) := by
      calc
        (H.indepNum : ℝ) * Real.log (1 + 1 / L) ≤ ((k : ℝ) - 1) * Real.log (1 + 1 / L) :=
          mul_le_mul_of_nonneg_right hcast_pred hlog_nn
        _ ≤ ((k : ℝ) - 1) * (1 / L) :=
          mul_le_mul_of_nonneg_left hlog_ub (sub_nonneg.mpr (by exact_mod_cast hk1))
    have hstrict : ((k : ℝ) - 1) * (1 / L) < (k : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      rw [← hL1, mul_one_div, div_lt_div_iff₀ hL_pos (by positivity)]
      have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hL_def : L = (n : ℝ) + 1 := by dsimp [L]; push_cast; ring
      linarith
    linarith
  · intro hkle
    have hkle_real : (k : ℝ) ≤ (H.indepNum : ℝ) := by exact_mod_cast hkle
    have hlog_nn : 0 ≤ Real.log (1 + 1 / L) := le_trans (by positivity) hlog_lb
    rw [← hL1]
    calc
      (k : ℝ) / (L + 1) = (k : ℝ) * (1 / (L + 1)) := by ring
      _ ≤ (k : ℝ) * Real.log (1 + 1 / L) := mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg k)
      _ ≤ (H.indepNum : ℝ) * Real.log (1 + 1 / L) := mul_le_mul_of_nonneg_right hkle_real hlog_nn

/-- Exact soundness and completeness of `independentSetToShortTermSLqPReal q` into
`shortTermSLqPNonMinUnaryLanguage q` for every real percentile $q \in (0, 100]$. -/
theorem independentSetToShortTermSLqPReal_mem_nonMin_iff {q : ℝ} (hq0 : 0 < q) (hq100 : q ≤ 100)
    (I : IndependentSetInstance) :
    independentSetToShortTermSLqPReal q I ∈ shortTermSLqPNonMinUnaryLanguage q ↔
      I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, H⟩, k⟩
  dsimp only [independentSetToShortTermSLqPReal]
  split_ifs with h1 h2
  · refine iff_of_true (unitDiagSLqPInstance_zero_mem hq0 hq100) ?_
    rcases h1 with rfl | ⟨hkn, hn2⟩
    · exact zero_mem_independentSetLanguage ⟨n, H⟩
    · rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk_pos
      · subst h0; exact zero_mem_independentSetLanguage ⟨n, H⟩
      · have hn1 : n = 1 := by omega
        have hk1 : k = 1 := by omega
        subst hn1 hk1
        rw [mem_independentSetLanguage_iff]
        exact ⟨{0}, ⟨fun u _ v _ hne ↦ (hne (Subsingleton.elim u v)).elim,
          Finset.card_singleton 0⟩⟩
  · refine iff_of_false
      (fun hmem ↦ unitDiagSLqPInstance_three_not_mem hq0 hq100 hmem.1) ?_
    rw [mem_independentSetLanguage_iff]
    rintro ⟨s, hs⟩
    have hcard : s.card ≤ n := s.card_le_univ.trans_eq (Fintype.card_fin n)
    have hsk := hs.2
    omega
  · have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := by omega
    rw [mem_independentSetLanguage_iff_le_indepNum]
    dsimp only
    obtain ⟨hnK, hperc⟩ := percentileNum_floor_witness (n := n) (by omega) hq0 hq100
    set K := ⌊100 * (n : ℝ) / q⌋₊
    have hL_gt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨pStar, hpStar, hmax, hval⟩ :=
      exists_isMaxOn_graphChannel_shortTermSLqPObj hn2 hnK H hL_gt
    rw [mem_shortTermSLqPNonMinUnaryLanguage_iff, mem_shortTermSLqPUnaryLanguage_iff,
      ShortTermSLqPInstance.threshold_apply, channel_graphSLqPInstance]
    dsimp only [graphSLqPInstance]
    rw [hperc, Nat.cast_one, ← rat_threshold_iff_le_indepNum hn2 hk1 hkn H]
    constructor
    · rintro ⟨⟨_, _, _, p, hp, hge⟩, _⟩
      exact hge.trans ((hmax hp).trans_eq hval)
    · intro hthresh
      exact ⟨⟨by omega, by omega, by omega, pStar, hpStar, hval ▸ hthresh⟩, hn2⟩

/-- Exact soundness and completeness of `independentSetToShortTermSLqPReal q` into
`shortTermSLqPUnaryLanguage q` for every real percentile $q \in (0, 100]$. -/
theorem independentSetToShortTermSLqPReal_mem_iff {q : ℝ} (hq0 : 0 < q) (hq100 : q ≤ 100)
    (I : IndependentSetInstance) :
    independentSetToShortTermSLqPReal q I ∈ shortTermSLqPUnaryLanguage q ↔
      I ∈ independentSetLanguage := by
  rw [← independentSetToShortTermSLqPReal_mem_nonMin_iff hq0 hq100 I,
    mem_shortTermSLqPNonMinUnaryLanguage_iff,
    and_iff_left (one_lt_percentileNum_independentSetToShortTermSLqPReal hq0 hq100 I)]

/-- Polynomial unary encoding size bound for `independentSetToShortTermSLqPReal q` at any fixed
real parameter $q \in \mathbb{R}$. -/
theorem exists_poly_bound_independentSetToShortTermSLqPReal (q : ℝ) :
    ∃ p : Polynomial ℕ, ∀ I : IndependentSetInstance,
      (encodeShortTermSLqPUnary (independentSetToShortTermSLqPReal q I)).length ≤
        p.eval (encodeIndependentSet I).length := by
  let c : ℕ := ⌊100 / q⌋₊ + 1
  let C₀ : ℕ := (encodeShortTermSLqPUnary (unitDiagSLqPInstance ⌊200 / q⌋₊ 3)).length + 10
  refine ⟨Polynomial.C C₀ + Polynomial.C (4 * c * c + 6) * (Polynomial.X + Polynomial.C 1) ^ 3,
    fun I ↦ ?_⟩
  rcases I with ⟨⟨n, H⟩, k⟩
  let L_in := (encodeIndependentSet (⟨n, H⟩, k)).length
  have hn_le : n ≤ L_in := by
    have hlen : L_in = n * n + k := length_encodeIndependentSet (⟨n, H⟩, k)
    have hnn : n ≤ n * n := by cases n with | zero => simp | succ m => nlinarith
    omega
  dsimp only [independentSetToShortTermSLqPReal]
  split_ifs with h1 h2
  · have hlen0 : (encodeShortTermSLqPUnary (unitDiagSLqPInstance ⌊200 / q⌋₊ 0)).length ≤ C₀ := by
      dsimp only [C₀]
      simp only [length_encodeShortTermSLqPUnary, unitDiagSLqPInstance]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    exact hlen0.trans (Nat.le_add_right _ _)
  · have hlen3 : (encodeShortTermSLqPUnary (unitDiagSLqPInstance ⌊200 / q⌋₊ 3)).length ≤ C₀ := by
      dsimp only [C₀]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    exact hlen3.trans (Nat.le_add_right _ _)
  · have hkn : k ≤ n := by omega
    set K := ⌊100 * (n : ℝ) / q⌋₊
    have hK_le : K ≤ c * n := by
      have hdiv_lt : 100 / q < (c : ℝ) := by
        dsimp [c]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (100 / q)
      have hmul_le : 100 * (n : ℝ) / q ≤ (c * n : ℕ) := by
        rw [Nat.cast_mul, show 100 * (n : ℝ) / q = (100 / q) * (n : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hdiv_lt.le (Nat.cast_nonneg n)
      exact (Nat.floor_le_floor hmul_le).trans_eq (Nat.floor_natCast _)
    have hgain_le : ∀ j k_col : Fin K,
        (graphSLqPInstance K n k H).gain j k_col ≤ (n + 1) * (n * n) + 1 := fun j k_col ↦ by
      dsimp only [graphSLqPInstance]
      split_ifs <;> omega
    have hsum_le : ∑ j : Fin K, ∑ k_col : Fin K, (graphSLqPInstance K n k H).gain j k_col ≤
        K * K * ((n + 1) * (n * n) + 1) := by
      calc
        ∑ j : Fin K, ∑ k_col : Fin K, (graphSLqPInstance K n k H).gain j k_col
          ≤ ∑ _j : Fin K, ∑ _k_col : Fin K, ((n + 1) * (n * n) + 1) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k_col _ ↦ hgain_le j k_col
        _ = K * K * ((n + 1) * (n * n) + 1) := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
    rw [length_encodeShortTermSLqPUnary]
    dsimp only [graphSLqPInstance]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    have hn2_Lin : n * n ≤ L_in := by
      have hlen : L_in = n * n + k := length_encodeIndependentSet (⟨n, H⟩, k)
      omega
    have hKK_Lin : K * K ≤ c * c * L_in := by
      calc
        K * K ≤ (c * n) * (c * n) := Nat.mul_le_mul hK_le hK_le
        _ = c * c * (n * n) := by ring
        _ ≤ c * c * L_in := Nat.mul_le_mul_left (c * c) hn2_Lin
    have hn3_Lin2 : (n + 1) * (n * n) + 1 ≤ (L_in + 1) ^ 2 := by
      have hprod : (n + 1) * (n * n) ≤ (L_in + 1) * L_in :=
        Nat.mul_le_mul (by omega) hn2_Lin
      nlinarith
    have hmain_prod : K * K * ((n + 1) * (n * n) + 1) ≤ c * c * (L_in + 1) ^ 3 := by
      calc
        K * K * ((n + 1) * (n * n) + 1) ≤ (c * c * L_in) * (L_in + 1) ^ 2 :=
          Nat.mul_le_mul hKK_Lin hn3_Lin2
        _ ≤ (c * c * (L_in + 1)) * (L_in + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (c * c) (Nat.le_succ L_in))
        _ = c * c * (L_in + 1) ^ 3 := by ring
    have hK_Lin2 : K ≤ c * (L_in + 1) :=
      hK_le.trans (Nat.mul_le_mul_left c (hn_le.trans (Nat.le_succ L_in)))
    have hc_le_cc : c ≤ c * c := by
      have hc1 : 1 ≤ c := by dsimp [c]; omega
      exact Nat.le_mul_of_pos_left c hc1
    have hK_cc : K ≤ c * c * (L_in + 1) ^ 3 := by
      have h1 : (L_in + 1) ≤ (L_in + 1) ^ 3 := by nlinarith
      calc
        K ≤ c * (L_in + 1) := hK_Lin2
        _ ≤ c * c * (L_in + 1) := Nat.mul_le_mul_right _ hc_le_cc
        _ ≤ c * c * (L_in + 1) ^ 3 := Nat.mul_le_mul_left _ h1
    have hKK_cc : K * K ≤ c * c * (L_in + 1) ^ 3 := by
      have h1 : L_in ≤ (L_in + 1) ^ 3 := by nlinarith
      exact hKK_Lin.trans (Nat.mul_le_mul_left (c * c) h1)
    have hlin_terms : (n + 1) + 1 + k + (n + 2) ≤ 6 * (L_in + 1) ^ 3 := by
      have hL1 : L_in + 1 ≤ (L_in + 1) ^ 3 := by nlinarith
      omega
    change K + (K * K + ∑ j : Fin K, ∑ k_col : Fin K, (graphSLqPInstance K n k H).gain j k_col) +
        (n + 1) + 1 + k + (n + 2) ≤
      C₀ + (4 * c * c + 6) * (L_in + 1) ^ 3
    nlinarith

/-! ### 3. Uniform Polynomial-Time Karp Reduction and Theorem 1 -/

private lemma nat_floor_div_eq_div (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℝ) / (b : ℝ)⌋₊ = a / b := by
  set d := a / b
  set r := a % b
  have hdivmod : b * d + r = a := Nat.div_add_mod a b
  have hr : r < b := Nat.mod_lt a hb
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · have hlt : (a : ℝ) / (b : ℝ) < ((d + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hb_real]
      have hlt_nat : a < (d + 1) * b := by rw [Nat.add_one_mul, mul_comm d b]; omega
      exact_mod_cast hlt_nat
    have hfl := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  · refine Nat.le_floor ?_
    rw [le_div_iff₀ hb_real]
    have hle_nat : d * b ≤ a := by rw [mul_comm d b]; omega
    exact_mod_cast hle_nat

private lemma floor_hundred_mul_div_rat (m qNum qDen : ℕ) (hqNum : 0 < qNum) (hqDen : 0 < qDen) :
    ⌊100 * (m : ℝ) / ((qNum : ℝ) / (qDen : ℝ))⌋₊ = (100 * m * qDen) / qNum := by
  have hqDen_ne : (qDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqDen.ne'
  have heq : 100 * (m : ℝ) / ((qNum : ℝ) / (qDen : ℝ)) =
      ((100 * m * qDen : ℕ) : ℝ) / (qNum : ℝ) := by
    push_cast
    field_simp [hqDen_ne]
  rw [heq, nat_floor_div_eq_div _ _ hqNum]

/-- Integer-arithmetic specialization of `independentSetToShortTermSLqPReal` for rational
percentiles $q = q_{\mathrm{num}} / q_{\mathrm{den}}$. -/
noncomputable def independentSetToShortTermSLqP (qNum qDen : ℕ) (I : IndependentSetInstance) :
    ShortTermSLqPInstance :=
  let n := I.1.1
  let H := I.1.2
  let k := I.2
  let K₂ := (200 * qDen) / qNum
  if k = 0 ∨ (k ≤ n ∧ n < 2) then
    unitDiagSLqPInstance K₂ 0
  else if n < k then
    unitDiagSLqPInstance K₂ 3
  else
    graphSLqPInstance ((100 * n * qDen) / qNum) n k H

theorem independentSetToShortTermSLqP_eq_real {qNum qDen : ℕ} (hqNum : 0 < qNum)
    (hqDen : 0 < qDen) (I : IndependentSetInstance) :
    independentSetToShortTermSLqP qNum qDen I =
      independentSetToShortTermSLqPReal ((qNum : ℝ) / (qDen : ℝ)) I := by
  have h2 : ⌊200 / ((qNum : ℝ) / (qDen : ℝ))⌋₊ = (200 * qDen) / qNum := by
    have h := floor_hundred_mul_div_rat 2 qNum qDen hqNum hqDen
    simpa [show (100 : ℝ) * (2 : ℝ) = 200 by norm_num,
      show 100 * 2 * qDen = 200 * qDen by ring] using h
  have hn := floor_hundred_mul_div_rat I.1.1 qNum qDen hqNum hqDen
  dsimp only [independentSetToShortTermSLqP, independentSetToShortTermSLqPReal]
  rw [h2, hn]

private lemma range_mul_eq_flatMap : ∀ (a b : ℕ),
    List.range (a * b) = (List.range a).flatMap fun j ↦ (List.range b).map fun k ↦ j * b + k
  | 0, _ => by simp
  | a + 1, b => by
    rw [Nat.add_one_mul, List.range_add, range_mul_eq_flatMap a b, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma encodeFinGraph_getD_entry' (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_nat (m := G.1) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

private lemma shortTermGainBits_graphSLqPInstance_eq_range (qNum qDen : ℕ)
    (I : IndependentSetInstance) :
    let n := I.1.1
    let K := (100 * n * qDen) / qNum
    shortTermGainBits (graphSLqPInstance K n I.2 I.1.2) =
      (List.range (K * K)).flatMap fun idx ↦
        let j := idx / K
        let k_col := idx % K
        let g :=
          if decide (j = k_col) then 1
          else if decide (K - n ≤ j) && decide (K - n ≤ k_col) then
            if (SimpleGraph.encodeFinGraph I.1).getD
                ((j - (K - n)) * n + (k_col - (K - n))) false then
              (n + 1) * (n * n)
            else 0
          else 0
        List.replicate g true ++ [false] := by
  classical
  rcases I with ⟨⟨n, H⟩, k⟩
  dsimp only
  generalize (100 * n * qDen) / qNum = K
  let entry (j k_col : ℕ) : ℕ :=
    if j = k_col then 1
    else if hjk : j < K ∧ k_col < K ∧ K - n ≤ j ∧ K - n ≤ k_col then
      if H.Adj ⟨j - (K - n), by omega⟩ ⟨k_col - (K - n), by omega⟩ then
        (n + 1) * (n * n)
      else 0
    else 0
  rw [shortTermGainBits_def]
  dsimp only [graphSLqPInstance]
  rw [flatMap_finRange_eq_range K _ (fun j ↦ (List.range K).flatMap fun k_col ↦
    List.replicate (entry j k_col) true ++ [false])]
  · rw [range_mul_eq_flatMap K K, List.flatMap_assoc]
    refine List.flatMap_congr fun j hj ↦ ?_
    have hjK : j < K := List.mem_range.mp hj
    have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le j) hjK
    rw [List.flatMap_map]
    refine List.flatMap_congr fun k_col hk_col ↦ ?_
    have hkK : k_col < K := List.mem_range.mp hk_col
    have hdiv : (j * K + k_col) / K = j := by
      rw [Nat.mul_comm j K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hkK, add_zero]
    have hmod : (j * K + k_col) % K = k_col := by
      rw [Nat.mul_comm j K, Nat.mul_add_mod, Nat.mod_eq_of_lt hkK]
    rw [hdiv, hmod]
    congr 2
    dsimp only [entry]
    by_cases hjk : j = k_col
    · subst hjk; simp
    · simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : K - n ≤ j ∧ K - n ≤ k_col
      · have hr_all : j < K ∧ k_col < K ∧ K - n ≤ j ∧ K - n ≤ k_col := ⟨hjK, hkK, hr⟩
        have hr_sub : (decide (K - n ≤ j) && decide (K - n ≤ k_col)) = true := by
          simp [hr.1, hr.2]
        simp only [eq_true hr_all, hr_sub, ↓reduceDIte, ↓reduceIte]
        let u : Fin n := ⟨j - (K - n), by omega⟩
        let v : Fin n := ⟨k_col - (K - n), by omega⟩
        have hbit := encodeFinGraph_getD_entry' ⟨n, H⟩ u v
        dsimp only [u, v] at hbit
        rw [hbit]
        by_cases hadj : H.Adj ⟨j - (K - n), by omega⟩ ⟨k_col - (K - n), by omega⟩ <;> simp [hadj]
      · have hr_all : ¬ (j < K ∧ k_col < K ∧ K - n ≤ j ∧ K - n ≤ k_col) :=
          fun h ↦ hr h.2.2
        have hr_sub : (decide (K - n ≤ j) && decide (K - n ≤ k_col)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases hr1 : K - n ≤ j
          · right; exact decide_eq_false (by omega)
          · left; exact decide_eq_false hr1
        simp only [eq_false hr_all, hr_sub, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · intro j
    refine flatMap_finRange_eq_range K _ _ fun k_col ↦ ?_
    congr 2
    dsimp only [entry]
    have hjeq : j = k_col ↔ j.val = k_col.val := Fin.ext_iff
    by_cases hjk : j.val = k_col.val
    · simp [hjeq.mpr hjk]
    · simp only [hjeq.not.mpr hjk, hjk, ↓reduceIte]
      by_cases hr : K - n ≤ j.val ∧ K - n ≤ k_col.val
      · simp only [j.2, k_col.2, eq_true hr, and_self, ↓reduceDIte]
      · simp only [eq_false hr, and_false, ↓reduceDIte]

/-- For any `qNum qDen : ℕ`, `independentSetToShortTermSLqP qNum qDen` is computable in polynomial
time from `encodeIndependentSet` to `encodeShortTermSLqPUnary`. -/
theorem computableInPolyTime_independentSetToShortTermSLqP (qNum qDen : ℕ) :
    ComputableInPolyTime encodeIndependentSet encodeShortTermSLqPUnary
      (independentSetToShortTermSLqP qNum qDen) := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := computableInPolyTime_numVertices_independentSet
  have hk0 := computableInPolyTime_target_independentSet
  have hgbits0 := computableInPolyTime_graph_independentSet.comp hbits0
  have hK0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ (100 * I.1.1 * qDen) / qNum) :=
    (((((computableInPolyTime_const encodeIndependentSet unaryUnit 100).prodMk hn0).comp
      computableInPolyTime_mul_unary).prodMk
        (computableInPolyTime_const encodeIndependentSet unaryUnit qDen)).comp
          computableInPolyTime_mul_unary).prodMk
            (computableInPolyTime_const encodeIndependentSet unaryUnit qNum) |>.comp
              computableInPolyTime_div_unary
  have hKK0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦
        ((100 * I.1.1 * qDen) / qNum) * ((100 * I.1.1 * qDen) / qNum)) :=
    (hK0.prodMk hK0).comp computableInPolyTime_mul_unary
  have pfst1 := computableInPolyTime_fst encodeIndependentSet unaryUnit
  have hidx1 := computableInPolyTime_snd encodeIndependentSet unaryUnit
  have hn1 := pfst1.comp hn0
  have hK1 := pfst1.comp hK0
  have hgbits1 := pfst1.comp hgbits0
  have hj1 := (hidx1.prodMk hK1).comp computableInPolyTime_div_unary
  have hkcol1 := (hidx1.prodMk hK1).comp computableInPolyTime_mod_unary
  have hKsubn1 := (hK1.prodMk hn1).comp computableInPolyTime_sub_unary
  have hu1 := (hj1.prodMk hKsubn1).comp computableInPolyTime_sub_unary
  have hv1 := (hkcol1.prodMk hKsubn1).comp computableInPolyTime_sub_unary
  have hgidx1 := (((hu1.prodMk hn1).comp computableInPolyTime_mul_unary).prodMk hv1).comp
    computableInPolyTime_add_unary
  have hadj1 := (hgbits1.prodMk hgidx1).comp computableInPolyTime_list_getD
  have hscale1 :=
    ((hn1.comp computableInPolyTime_succ_unary).prodMk
      ((hn1.prodMk hn1).comp computableInPolyTime_mul_unary)).comp computableInPolyTime_mul_unary
  have hc_diag := (hj1.prodMk hkcol1).comp computableInPolyTime_eq_unary
  have hc_edge := ((hKsubn1.prodMk hj1).comp computableInPolyTime_le_unary).and
    ((hKsubn1.prodMk hkcol1).comp computableInPolyTime_le_unary)
  have hgval1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : IndependentSetInstance × ℕ ↦
        let n := p.1.1.1
        let K := (100 * n * qDen) / qNum
        let j := p.2 / K
        let k_col := p.2 % K
        if decide (j = k_col) then 1
        else if decide (K - n ≤ j) && decide (K - n ≤ k_col) then
          if (SimpleGraph.encodeFinGraph p.1.1).getD
              ((j - (K - n)) * n + (k_col - (K - n))) false then
            (n + 1) * (n * n)
          else 0
        else 0) :=
    ComputableInPolyTime.ite hc_diag (computableInPolyTime_const enc1 unaryUnit 1)
      (ComputableInPolyTime.ite hc_edge
        (ComputableInPolyTime.ite hadj1 hscale1 (computableInPolyTime_const enc1 unaryUnit 0))
        (computableInPolyTime_const enc1 unaryUnit 0))
  have hchunk1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × ℕ ↦
        let n := p.1.1.1
        let K := (100 * n * qDen) / qNum
        let j := p.2 / K
        let k_col := p.2 % K
        let g :=
          if decide (j = k_col) then 1
          else if decide (K - n ≤ j) && decide (K - n ≤ k_col) then
            if (SimpleGraph.encodeFinGraph p.1.1).getD
                ((j - (K - n)) * n + (k_col - (K - n))) false then
              (n + 1) * (n * n)
            else 0
          else 0
        List.replicate g true ++ [false]) :=
    (((hgval1.prodMk (computableInPolyTime_const enc1 encodeBool true)).comp
      computableInPolyTime_list_replicate).prodMk
        (computableInPolyTime_const enc1 (id : List Bool → List Bool) [false])).comp
          computableInPolyTime_list_append
  have hgain_main := hKK0.build_flatMap_bool hchunk1
  have hnoise0 := hn0.comp computableInPolyTime_succ_unary
  have hmaxp0 := computableInPolyTime_const encodeIndependentSet unaryUnit 1
  have htd0 := hnoise0.comp computableInPolyTime_succ_unary
  have hbranch_main :=
    (((hK0.prodMk hgain_main).prodMk (hnoise0.prodMk hmaxp0)).prodMk (hk0.prodMk htd0))
  let K₂ := (200 * qDen) / qNum
  let tupOf (inst : ShortTermSLqPInstance) : (((ℕ × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ)) :=
    (((inst.numUsers, shortTermGainBits inst), (inst.noiseVar, inst.maxPower)),
      (inst.threshNum, inst.threshDen))
  have hbranch_yes := computableInPolyTime_const encodeIndependentSet rawShortTermUnaryEnc
    (tupOf (unitDiagSLqPInstance K₂ 0))
  have hbranch_no := computableInPolyTime_const encodeIndependentSet rawShortTermUnaryEnc
    (tupOf (unitDiagSLqPInstance K₂ 3))
  have hc_yes :=
    ((hk0.prodMk (computableInPolyTime_const encodeIndependentSet unaryUnit 0)).comp
      computableInPolyTime_eq_unary).or
        (((hk0.prodMk hn0).comp computableInPolyTime_le_unary).and
          ((hn0.prodMk (computableInPolyTime_const encodeIndependentSet unaryUnit 2)).comp
            computableInPolyTime_lt_unary))
  have hc_no := (hn0.prodMk hk0).comp computableInPolyTime_lt_unary
  have hraw := ComputableInPolyTime.ite hc_yes hbranch_yes
    (ComputableInPolyTime.ite hc_no hbranch_no hbranch_main)
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq : encodeShortTermSLqPUnary (independentSetToShortTermSLqP qNum qDen I) =
      rawShortTermUnaryEnc
        (if (decide (I.2 = 0) || (decide (I.2 ≤ I.1.1) && decide (I.1.1 < 2))) = true then
          tupOf (unitDiagSLqPInstance K₂ 0)
        else if decide (I.1.1 < I.2) = true then
          tupOf (unitDiagSLqPInstance K₂ 3)
        else
          ((((100 * I.1.1 * qDen) / qNum,
             (List.range (((100 * I.1.1 * qDen) / qNum) * ((100 * I.1.1 * qDen) / qNum))).flatMap
               fun idx ↦
                 let n := I.1.1
                 let K := (100 * n * qDen) / qNum
                 let j := idx / K
                 let k_col := idx % K
                 let g :=
                   if decide (j = k_col) then 1
                   else if decide (K - n ≤ j) && decide (K - n ≤ k_col) then
                     if (SimpleGraph.encodeFinGraph I.1).getD
                         ((j - (K - n)) * n + (k_col - (K - n))) false then
                       (n + 1) * (n * n)
                     else 0
                   else 0
                 List.replicate g true ++ [false]),
            (I.1.1 + 1, 1)),
           (I.2, I.1.1 + 1 + 1))) := by
    change rawShortTermUnaryEnc (tupOf (independentSetToShortTermSLqP qNum qDen I)) = _
    apply congrArg rawShortTermUnaryEnc
    dsimp only [independentSetToShortTermSLqP]
    by_cases h1 : I.2 = 0 ∨ (I.2 ≤ I.1.1 ∧ I.1.1 < 2)
    · have hb1 : (decide (I.2 = 0) || (decide (I.2 ≤ I.1.1) && decide (I.1.1 < 2))) = true := by
        rcases h1 with h0 | ⟨hkn, hn2⟩ <;> simp [*]
      simp only [eq_true h1, hb1, ↓reduceIte, K₂]
    · have hb1 : (decide (I.2 = 0) || (decide (I.2 ≤ I.1.1) && decide (I.1.1 < 2))) = false := by
        rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff]
        refine ⟨decide_eq_false fun h0 ↦ h1 (Or.inl h0), ?_⟩
        by_cases hkn : I.2 ≤ I.1.1
        · right; exact decide_eq_false fun hn2 ↦ h1 (Or.inr ⟨hkn, hn2⟩)
        · left; exact decide_eq_false hkn
      simp only [eq_false h1, hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : I.1.1 < I.2
      · simp only [eq_true h2, decide_true, ↓reduceIte, K₂]
      · simp only [eq_false h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [tupOf]
        rw [shortTermGainBits_graphSLqPInstance_eq_range]
        rfl
  simpa [heq] using hout

private lemma rat_to_nat_div {q : ℚ} (hq0 : 0 < q) (hq100 : q ≤ 100) :
    ∃ qNum qDen : ℕ, 0 < qNum ∧ 0 < qDen ∧
      (q : ℝ) = (qNum : ℝ) / (qDen : ℝ) ∧
      0 < (qNum : ℝ) / (qDen : ℝ) ∧ (qNum : ℝ) / (qDen : ℝ) ≤ 100 := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  let qNum : ℕ := q.num.toNat
  let qDen : ℕ := q.den
  have hqNum_pos : 0 < qNum := Int.pos_iff_toNat_pos.mp hnum_pos
  have hqDen_pos : 0 < qDen := q.den_pos
  have hq_eq : (q : ℝ) = (qNum : ℝ) / (qDen : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have htoNat : (qNum : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast htoNat.symm
  have hq0_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq100_real : (q : ℝ) ≤ 100 := by exact_mod_cast hq100
  exact ⟨qNum, qDen, hqNum_pos, hqDen_pos, hq_eq, hq_eq ▸ hq0_real, hq_eq ▸ hq100_real⟩

/-- Polynomial-time many-one (Karp) reduction from `Computability.independentSetLanguage` to the
unary-encoded non-minimum-percentile ($K_q > 1$) short-term SLqP decision language for every fixed
rational percentile $q \in \mathbb{Q} \cap (0, 100]$. -/
theorem polyTimeManyOneReducible_independentSet_shortTermSLqPNonMinUnary {q : ℚ}
    (hq0 : 0 < q) (hq100 : q ≤ 100) :
    PolyTimeManyOneReducible encodeIndependentSet encodeShortTermSLqPUnary
      independentSetLanguage (shortTermSLqPNonMinUnaryLanguage (q : ℝ)) := by
  obtain ⟨qNum, qDen, hqNum, hqDen, hq_eq, hqr0, hqr100⟩ := rat_to_nat_div hq0 hq100
  rw [hq_eq, polyTimeManyOneReducible_iff]
  refine ⟨independentSetToShortTermSLqP qNum qDen,
    computableInPolyTime_independentSetToShortTermSLqP qNum qDen, fun I ↦ ?_⟩
  rw [independentSetToShortTermSLqP_eq_real hqNum hqDen I]
  exact (independentSetToShortTermSLqPReal_mem_nonMin_iff hqr0 hqr100 I).symm

/-- Polynomial-time many-one (Karp) reduction from `Computability.independentSetLanguage` to the
unary-encoded short-term SLqP decision language for every fixed rational percentile
$q \in \mathbb{Q} \cap (0, 100]$. -/
theorem polyTimeManyOneReducible_independentSet_shortTermSLqPUnary {q : ℚ}
    (hq0 : 0 < q) (hq100 : q ≤ 100) :
    PolyTimeManyOneReducible encodeIndependentSet encodeShortTermSLqPUnary
      independentSetLanguage (shortTermSLqPUnaryLanguage (q : ℝ)) := by
  obtain ⟨qNum, qDen, hqNum, hqDen, hq_eq, hqr0, hqr100⟩ := rat_to_nat_div hq0 hq100
  rw [hq_eq, polyTimeManyOneReducible_iff]
  refine ⟨independentSetToShortTermSLqP qNum qDen,
    computableInPolyTime_independentSetToShortTermSLqP qNum qDen, fun I ↦ ?_⟩
  rw [independentSetToShortTermSLqP_eq_real hqNum hqDen I]
  exact (independentSetToShortTermSLqPReal_mem_iff hqr0 hqr100 I).symm

/-- Polynomial-time many-one reduction from `Computability.threeSATLanguage` to
`shortTermSLqPNonMinUnaryLanguage (q : ℝ)` for every rational $q \in \mathbb{Q} \cap (0, 100]$. -/
theorem polyTimeManyOneReducible_threeSAT_shortTermSLqPNonMinUnary {q : ℚ}
    (hq0 : 0 < q) (hq100 : q ≤ 100) :
    PolyTimeManyOneReducible encodeThreeSAT encodeShortTermSLqPUnary
      threeSATLanguage (shortTermSLqPNonMinUnaryLanguage (q : ℝ)) :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    (polyTimeManyOneReducible_independentSet_shortTermSLqPNonMinUnary hq0 hq100)

/-- Polynomial-time many-one reduction from `Computability.threeSATLanguage` to
`shortTermSLqPUnaryLanguage (q : ℝ)` for every rational $q \in \mathbb{Q} \cap (0, 100]$. -/
theorem polyTimeManyOneReducible_threeSAT_shortTermSLqPUnary {q : ℚ}
    (hq0 : 0 < q) (hq100 : q ≤ 100) :
    PolyTimeManyOneReducible encodeThreeSAT encodeShortTermSLqPUnary
      threeSATLanguage (shortTermSLqPUnaryLanguage (q : ℝ)) :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    (polyTimeManyOneReducible_independentSet_shortTermSLqPUnary hq0 hq100)

/-- **Theorem 1 (`\label{NP_hard_theorem}`, non-minimum percentile $K_q > 1$ form)**: for every
fixed rational percentile $q \in \mathbb{Q} \cap (0, 100]$, the short-term SLqP power-control
decision problem restricted to non-minimum percentiles ($K_q > 1$) is strongly $\mathrm{NP}$-hard
(i.e., `Computability.IsNPHard` under unary parameter encoding `encodeShortTermSLqPUnary`). -/
theorem shortTermSLqPNonMinUnaryLanguage_isNPHard {q : ℚ} (hq0 : 0 < q) (hq100 : q ≤ 100) :
    IsNPHard encodeShortTermSLqPUnary (shortTermSLqPNonMinUnaryLanguage (q : ℝ)) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_shortTermSLqPNonMinUnary hq0 hq100)

/-- **Theorem 1 (`\label{NP_hard_theorem}`, full fixed-percentile form)**: for every fixed rational
percentile $q \in \mathbb{Q} \cap (0, 100]$, the short-term SLqP power-control decision problem is
strongly $\mathrm{NP}$-hard (`Computability.IsNPHard` under unary parameter encoding
`encodeShortTermSLqPUnary`). -/
theorem shortTermSLqPUnaryLanguage_isNPHard {q : ℚ} (hq0 : 0 < q) (hq100 : q ≤ 100) :
    IsNPHard encodeShortTermSLqPUnary (shortTermSLqPUnaryLanguage (q : ℝ)) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_shortTermSLqPUnary hq0 hq100)

/-- Non-vacuity and non-tautology separation witness: for every real percentile $q \in (0, 100]$,
there exist concrete $K_q > 1$ wireless instances `instYes` and `instNo` (constructed from
`yesWitnessIndependentSet` and `noWitnessIndependentSet`) such that `instYes` belongs to
`shortTermSLqPNonMinUnaryLanguage q` and `instNo` does not belong to
`shortTermSLqPUnaryLanguage q`. -/
theorem exists_mem_and_not_mem_shortTermSLqPNonMinUnaryLanguage {q : ℝ} (hq0 : 0 < q)
    (hq100 : q ≤ 100) :
    ∃ instYes instNo : ShortTermSLqPInstance,
      1 < percentileNum instYes.numUsers q ∧
      1 < percentileNum instNo.numUsers q ∧
      instYes ∈ shortTermSLqPNonMinUnaryLanguage q ∧
      instNo ∉ shortTermSLqPUnaryLanguage q :=
  ⟨independentSetToShortTermSLqPReal q yesWitnessIndependentSet,
   independentSetToShortTermSLqPReal q noWitnessIndependentSet,
   one_lt_percentileNum_independentSetToShortTermSLqPReal hq0 hq100 yesWitnessIndependentSet,
   one_lt_percentileNum_independentSetToShortTermSLqPReal hq0 hq100 noWitnessIndependentSet,
   (independentSetToShortTermSLqPReal_mem_nonMin_iff hq0 hq100 yesWitnessIndependentSet).mpr
     yesWitnessIndependentSet_mem,
   fun hmem ↦ noWitnessIndependentSet_not_mem
     ((independentSetToShortTermSLqPReal_mem_iff hq0 hq100 noWitnessIndependentSet).mp hmem)⟩

end Papers.arxiv_2403_16344
