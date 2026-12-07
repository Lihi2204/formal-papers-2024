module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2410_15563.QTranslation

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Computability.RE

/-!
# Monotone Solovay Reducibility and Separation from Solovay Reducibility

This module formalizes Section 1.2 of Ivan Titov's preprint *Variants of Solovay reducibility*
(`arXiv:2410.15563v3`) under standard Lean axioms, building on `QTranslation.lean`:

- Monotone $\mathbb{Q}$-translation lower bounds and left-limit convergence
  (`monotoneQTranslation_ge_of_le`, `counterexample_monotoneQTranslation_ge_beta`,
  `monotoneQTranslation_tendsto_of_tendsto`).
- Standalone left-c.e. equivalence and upward/downward closure under monotone and standard Solovay
  reducibilities (`leftce_standalone_equivalence_monotone`, `leftce_downward_closed_monotone`,
  `leftce_upward_closed_monotone`, `leftce_closed_monotone`, `leftce_downward_closed_solovay`),
  together with boundary counterexamples (`counterexample_leftce_equiv_monotone_at_zero`,
  `counterexample_leftce_equiv_monotone_gt_one`,
  `counterexample_leftce_upward_closed_monotone_neg`).
- Measure-theoretic construction of a non-left-c.e. real $\beta \in (0, 1)$ with
  $1 \le_{\mathrm{S}} \beta$, proving that $\le_{\mathrm{S}}^{\mathrm{m}}$ is strictly stronger
  than $\le_{\mathrm{S}}$ (`one_solovay_reducible_to_nonleftce`,
  `monotone_solovay_strictly_stronger`, `totalSolovayReducible_half`).

## Main declarations

- `Papers.arxiv_2410_15563.monotoneQTranslation_ge_of_le`,
  `Papers.arxiv_2410_15563.counterexample_monotoneQTranslation_ge_beta`,
  `Papers.arxiv_2410_15563.monotoneQTranslation_tendsto_of_tendsto`.
- `Papers.arxiv_2410_15563.leftce_standalone_equivalence_monotone`,
  `Papers.arxiv_2410_15563.leftce_downward_closed_monotone`,
  `Papers.arxiv_2410_15563.leftce_upward_closed_monotone`,
  `Papers.arxiv_2410_15563.leftce_closed_monotone`,
  `Papers.arxiv_2410_15563.leftce_downward_closed_solovay`,
  `Papers.arxiv_2410_15563.counterexample_leftce_equiv_monotone_at_zero`,
  `Papers.arxiv_2410_15563.counterexample_leftce_equiv_monotone_gt_one`,
  `Papers.arxiv_2410_15563.counterexample_leftce_upward_closed_monotone_neg`.
- `Papers.arxiv_2410_15563.one_solovay_reducible_to_nonleftce`,
  `Papers.arxiv_2410_15563.monotone_solovay_strictly_stronger`,
  `Papers.arxiv_2410_15563.totalSolovayReducible_half`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`), Section 1.2:
  `\label{monotone-function-left-and-right-to-limit}`, `\label{monotone-is-strictly-stronger}`.

## Formalization Notes

- In Section 1.2 of `arXiv:2410.15563v3` (`\label{monotone-function-left-and-right-to-limit}`,
  part (a), line 230), the bound for $q \ge \beta$ in $\mathrm{dom}(g)$ is stated as
  $g(q) \ge \beta$, which fails when $\alpha < \beta$
  (`counterexample_monotoneQTranslation_ge_beta`); the valid bound is $g(q) \ge \alpha$
  (`monotoneQTranslation_ge_of_le`).
- `\label{leftce-standalone-equivalence-monotone}` (line 238) and
  `\label{leftce-standalone-monotone}` (line 271) quantify over $\alpha, \beta \in \mathbb{R}$,
  whereas $\mathbb{Q}$-translation functions have domain and range in $\mathbb{Q} \cap [0, 1)$, so
  the standalone equivalence requires $\alpha, \beta \in (0, 1]$
  (`counterexample_leftce_equiv_monotone_at_zero`, `counterexample_leftce_equiv_monotone_gt_one`)
  and upward closure under $\le_{\mathrm{S}}^{\mathrm{m}}$ requires $0 \le \beta$
  (`counterexample_leftce_upward_closed_monotone_neg`), while downward closure holds
  unconditionally.
-/

@[expose] public section

open scoped Topology ENNReal

namespace Papers.arxiv_2410_15563

open Computability MeasureTheory

/-! ### Private computability and real-analysis helpers -/

private abbrev encodeRat (q : ℚ) : ℕ :=
  @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma Ioo_mem_nhdsWithin_Iio {a b : ℝ} (h : a < b) :
    Set.Ioo a b ∈ nhdsWithin b (Set.Iio b) := by
  rw [show Set.Ioo a b = Set.Iio b ∩ Set.Ioi a by ext x; exact and_comm]
  exact inter_mem_nhdsWithin (Set.Iio b) (Ioi_mem_nhds h)

private lemma exists_mem_rfind_bool {p : ℕ → Bool} (h : ∃ n, p n = true) :
    ∃ n, n ∈ Nat.rfind fun k ↦ Part.some (p k) :=
  Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ⟨h.choose, by simp [h.choose_spec], fun _ ↦ trivial⟩)

private lemma mem_rfind_bool_iff {p : ℕ → Bool} {n : ℕ} :
    n ∈ Nat.rfind (fun k ↦ Part.some (p k)) ↔ p n = true ∧ ∀ m < n, p m = false := by
  rw [Nat.mem_rfind (p := fun k ↦ Part.some (p k))]
  simp only [Part.mem_some_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun m hm ↦ (h2 hm).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun {m} hm ↦ (h2 m hm).symm⟩⟩

private lemma ratCast_strictMono_lt {f : ℕ → ℚ} {x : ℝ} (hf : StrictMono f)
    (htend : Filter.Tendsto (fun n ↦ (f n : ℝ)) Filter.atTop (𝓝 x)) (n : ℕ) :
    (f n : ℝ) < x :=
  (Rat.cast_lt.mpr (hf (Nat.lt_succ_self n))).trans_le (ge_of_tendsto htend
    ((Filter.eventually_ge_atTop (n + 1)).mono fun _ hm ↦ Rat.cast_le.mpr (hf.monotone hm)))

private lemma strictMono_shift_pos {x : ℝ} (hx : 0 < x) {f : ℕ → ℚ}
    (hf_comp : Computable f) (hf_strict : StrictMono f)
    (hf_tend : Filter.Tendsto (fun n ↦ (f n : ℝ)) Filter.atTop (𝓝 x)) :
    ∃ f₁ : ℕ → ℚ, 0 < f₁ 0 ∧ Computable f₁ ∧ StrictMono f₁ ∧
      Filter.Tendsto (fun n ↦ (f₁ n : ℝ)) Filter.atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := (hf_tend.eventually (lt_mem_nhds hx)).exists
  have hN' : 0 < (fun n ↦ f (n + N)) 0 := Rat.cast_lt (K := ℝ).mp (by simpa using hN)
  exact ⟨fun n ↦ f (n + N), hN',
    hf_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)),
    fun m n hmn ↦ hf_strict (by omega), (Filter.tendsto_add_atTop_iff_nat N).mpr hf_tend⟩

private lemma strictMono_prepend_zero {x : ℝ} {f : ℕ → ℚ} (hf0 : 0 < f 0)
    (hf_comp : Computable f) (hf_strict : StrictMono f)
    (hf_tend : Filter.Tendsto (fun n ↦ (f n : ℝ)) Filter.atTop (𝓝 x)) :
    ∃ f₀ : ℕ → ℚ, f₀ 0 = 0 ∧ (∀ m : ℕ, f₀ (m + 1) = f m) ∧
      Computable f₀ ∧ StrictMono f₀ ∧
      Filter.Tendsto (fun n ↦ (f₀ n : ℝ)) Filter.atTop (𝓝 x) ∧
      ∀ n : ℕ, (f₀ n : ℝ) < x := by
  let f₀ : ℕ → ℚ := fun n ↦ Nat.casesOn n 0 f
  have hf₀_strict : StrictMono f₀ := strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => exact hf0
    | succ m => exact hf_strict (Nat.lt_succ_self m)
  have hf₀_tend : Filter.Tendsto (fun n ↦ (Rat.cast (f₀ n) : ℝ)) Filter.atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop] at hf_tend ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hf_tend ε hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
    simpa [f₀, Nat.add_comm 1 m] using hN m (by omega)
  exact ⟨f₀, rfl, fun _ ↦ rfl,
    Computable.nat_casesOn Computable.id (Computable.const 0) (hf_comp.comp Computable.snd).to₂,
    hf₀_strict, hf₀_tend, ratCast_strictMono_lt hf₀_strict hf₀_tend⟩

private lemma strictMono_shift_prepend_zero {x : ℝ} (hx : 0 < x) {f : ℕ → ℚ}
    (hf_comp : Computable f) (hf_strict : StrictMono f)
    (hf_tend : Filter.Tendsto (fun n ↦ (f n : ℝ)) Filter.atTop (𝓝 x)) :
    ∃ f₀ : ℕ → ℚ, f₀ 0 = 0 ∧ Computable f₀ ∧ StrictMono f₀ ∧
      Filter.Tendsto (fun n ↦ (f₀ n : ℝ)) Filter.atTop (𝓝 x) ∧
      ∀ n : ℕ, (f₀ n : ℝ) < x := by
  obtain ⟨f₁, hf₁_pos, hf₁_comp, hf₁_strict, hf₁_tend⟩ :=
    strictMono_shift_pos hx hf_comp hf_strict hf_tend
  obtain ⟨f₀, h0, _, hc, hs, ht, hlt⟩ :=
    strictMono_prepend_zero hf₁_pos hf₁_comp hf₁_strict hf₁_tend
  exact ⟨f₀, h0, hc, hs, ht, hlt⟩

private lemma computable_ratLe_bool : Computable₂ (fun p q : ℚ ↦ decide (p ≤ q)) := by
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact Computable₂.mk (hb_comp.of_eq fun p ↦ by simp [congrFun hb_eq p])

private lemma computable_ratLt_bool : Computable₂ (fun p q : ℚ ↦ decide (p < q)) := by
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  exact Computable₂.mk (hb_comp.of_eq fun p ↦ by simp [congrFun hb_eq p])

private lemma computable_unitRatBool :
    Computable fun q : ℚ ↦ decide (0 ≤ q) && decide (q < 1) :=
  Primrec.and.to_comp.comp
    (computable_ratLe_bool.comp (Computable.const (0 : ℚ)) Computable.id)
    (computable_ratLt_bool.comp Computable.id (Computable.const (1 : ℚ)))

private def partIter {α : Type*} (x₀ : α) (step : ℕ → α →. α) : ℕ →. α
  | 0 => Part.some x₀
  | n + 1 => (partIter x₀ step n).bind (step n)

private lemma partIter_succ {α : Type*} (x₀ : α) (step : ℕ → α →. α) (n : ℕ) :
    partIter x₀ step (n + 1) = (partIter x₀ step n).bind (step n) := rfl

private lemma partrec_partIter {α : Type*} [Primcodable α] {x₀ : α}
    {step : ℕ → α →. α} (hstep : Partrec₂ step) :
    Partrec (partIter x₀ step) := by
  have hrec : ∀ k : ℕ,
      Nat.rec (Part.some x₀) (fun y IH ↦ IH.bind (step y)) k = partIter x₀ step k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (·.bind (step k)) ih
  exact (Partrec.nat_rec Computable.id (Computable.const x₀).partrec
    (hstep.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun n ↦ hrec n

private lemma computable_rfind_iter {α : Type*} [Primcodable α]
    (x₀ : α) (good : ℕ → α → ℕ → Bool) (step : ℕ → α → ℕ → α)
    (hgood : Computable fun p : (ℕ × α) × ℕ ↦ good p.1.1 p.1.2 p.2)
    (hstep : Computable fun p : (ℕ × α) × ℕ ↦ step p.1.1 p.1.2 p.2)
    (Inv : α → Prop) (hx₀ : Inv x₀)
    (hex : ∀ n x, Inv x → ∃ c, good n x c = true)
    (hinv : ∀ n x c, Inv x → good n x c = true → Inv (step n x c)) :
    ∃ seq : ℕ → α, seq 0 = x₀ ∧ Computable seq ∧
      ∀ n : ℕ, Inv (seq n) ∧ ∃ c, good n (seq n) c = true ∧ seq (n + 1) = step n (seq n) c := by
  let nextPart : ℕ → α →. α := fun n x ↦
    (Nat.rfind fun c ↦ Part.some (good n x c)).map (step n x)
  have hgood₂ : Partrec₂ (fun (na : ℕ × α) (c : ℕ) ↦ Part.some (good na.1 na.2 c)) :=
    hgood.partrec
  have hnext_part : Partrec₂ nextPart := (Partrec.rfind hgood₂).map hstep.to₂
  let seqPart : ℕ →. α := partIter x₀ nextPart
  have hseq_part : Partrec seqPart := partrec_partIter hnext_part
  have hseq_inv : ∀ n : ℕ, ∃ x ∈ seqPart n, Inv x := by
    intro n
    induction n with
    | zero => exact ⟨x₀, Part.mem_some x₀, hx₀⟩
    | succ n ih =>
      obtain ⟨x, hx, hIx⟩ := ih
      obtain ⟨cMin, hcMin⟩ := exists_mem_rfind_bool (hex n x hIx)
      refine ⟨step n x cMin, ?_, hinv n x cMin hIx (mem_rfind_bool_iff.mp hcMin).1⟩
      dsimp only [seqPart]; rw [partIter_succ, Part.mem_bind_iff]
      exact ⟨x, hx, Part.mem_map _ hcMin⟩
  have hseq_dom : ∀ n : ℕ, (seqPart n).Dom := fun n ↦ (hseq_inv n).choose_spec.1.fst
  let seq : ℕ → α := fun n ↦ (seqPart n).get (hseq_dom n)
  have hseq_comp : Computable seq :=
    Partrec.of_eq_tot hseq_part fun n ↦ Part.get_mem (hseq_dom n)
  refine ⟨seq, Part.mem_unique (Part.get_mem (hseq_dom 0)) (Part.mem_some x₀), hseq_comp,
    fun n ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, _⟩ := hseq_inv n
    dsimp only [seq]; rwa [Part.mem_unique (Part.get_mem (hseq_dom n)) hx]
  · have hmem : seq (n + 1) ∈ seqPart (n + 1) := Part.get_mem (hseq_dom (n + 1))
    dsimp only [seqPart] at hmem
    rw [partIter_succ, Part.mem_bind_iff] at hmem
    obtain ⟨x, hx, hnext⟩ := hmem
    rw [Part.mem_unique hx (Part.get_mem (hseq_dom n)), Part.mem_map_iff] at hnext
    obtain ⟨cMin, hcMin, hstep_eq⟩ := hnext
    exact ⟨cMin, (mem_rfind_bool_iff.mp hcMin).1, hstep_eq.symm⟩

private def ratRunningMax (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n + 1 => Max.max (ratRunningMax f n) (f (n + 1))

private lemma computable_ratRunningMax {f : ℕ → ℚ} (hf : Computable f) :
    Computable (ratRunningMax f) := by
  have hmax : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
    refine Computable₂.mk <| (Computable.cond
      (computable_ratLe_bool.comp Computable.fst Computable.snd)
      Computable.snd Computable.fst).of_eq fun p ↦ ?_
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]
  exact (Computable.nat_rec Computable.id (Computable.const (f 0))
    (hmax.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (Max.max · (f (n + 1))) ih

private lemma monotone_ratRunningMax (f : ℕ → ℚ) : Monotone (ratRunningMax f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_ratRunningMax (f : ℕ → ℚ) : ∀ n : ℕ, f n ≤ ratRunningMax f n
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma ratRunningMax_lt_of_forall_lt {f : ℕ → ℚ} {x : ℝ}
    (hf : ∀ n : ℕ, (f n : ℝ) < x) : ∀ n : ℕ, (ratRunningMax f n : ℝ) < x
  | 0 => hf 0
  | n + 1 => by
    rw [ratRunningMax, Rat.cast_max]
    exact max_lt (ratRunningMax_lt_of_forall_lt hf n) (hf (n + 1))

private def restrictUnitQ (g : ℚ →. ℚ) (q : ℚ) : Part ℚ :=
  if 0 ≤ q ∧ q < 1 then g q else Part.none

private lemma mem_restrictUnitQ_iff {g : ℚ →. ℚ} {q r : ℚ} :
    r ∈ restrictUnitQ g q ↔ (0 ≤ q ∧ q < 1) ∧ r ∈ g q := by
  dsimp only [restrictUnitQ]; split_ifs with h <;> simp [h]

private lemma partrec_restrictUnitQ {g : ℚ →. ℚ} (hg : Partrec g) :
    Partrec (restrictUnitQ g) := by
  let gateOpt : ℚ → Option ℚ := fun q ↦
    bif decide (0 ≤ q) && decide (q < 1) then some q else none
  have hgate : Partrec fun q : ℚ ↦ (gateOpt q : Part ℚ) :=
    Computable.ofOption (Computable.cond computable_unitRatBool
      (Computable.option_some.comp Computable.id) (Computable.const none))
  refine (hgate.bind (hg.comp Computable.snd).to₂).of_eq fun q ↦ ?_
  ext r; rw [Part.mem_bind_iff, mem_restrictUnitQ_iff]
  by_cases h : 0 ≤ q ∧ q < 1 <;> simp [gateOpt, h]

private lemma exists_computable_stage_of_partrec {g : ℚ →. ℚ} (hg : Partrec g) :
    ∃ step : ℕ → ℚ → Option ℚ, Computable₂ step ∧
      (∀ s q r, r ∈ step s q → r ∈ g q) ∧
      (∀ q r, r ∈ g q → ∃ s, r ∈ step s q) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hg
  let step : ℕ → ℚ → Option ℚ := fun s q ↦
    (Nat.Partrec.Code.evaln s c (encodeRat q)).map (Denumerable.ofNat ℚ)
  have hstep_comp : Computable₂ step := by
    have hevaln : Computable fun p : ℕ × ℚ ↦ Nat.Partrec.Code.evaln p.1 c (encodeRat p.2) :=
      (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd))).to_comp
    exact Computable₂.mk <|
      Computable.option_map hevaln ((Computable.ofNat ℚ).comp Computable.snd).to₂
  refine ⟨step, hstep_comp, fun s q r hr ↦ ?_, fun q r hr ↦ ?_⟩
  · dsimp only [step] at hr
    rw [Option.mem_def, Option.map_eq_some_iff] at hr
    obtain ⟨m, hm, rfl⟩ := hr
    have hmem : m ∈ c.eval (encodeRat q) := Nat.Partrec.Code.evaln_sound hm
    rw [hc] at hmem; dsimp only [encodeRat] at hmem
    rw [@Encodable.encodek ℚ Primcodable.toEncodable q, Part.coe_some, Part.bind_some,
      Part.mem_map_iff] at hmem
    obtain ⟨r', hr', rfl⟩ := hmem
    rwa [Denumerable.ofNat_encode]
  · have hmem : encodeRat r ∈ c.eval (encodeRat q) := by
      rw [hc]; dsimp only [encodeRat]
      rw [@Encodable.encodek ℚ Primcodable.toEncodable q, Part.coe_some, Part.bind_some,
        Part.mem_map_iff]
      exact ⟨r, hr, rfl⟩
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    refine ⟨s, ?_⟩
    dsimp only [step]; rw [Option.mem_def, hs, Option.map_some, ofNat_encodeRat]

/-! ### Section 1.2: Monotone Solovay reducibility and separation from Solovay reducibility -/

section MonotoneSolovay

/-- If $g$ is a monotone $\mathbb{Q}$-translation function from $\beta$ to $\alpha$ and
$g(q)$ is defined at a rational $q \ge \beta$, then $g(q) \ge \alpha$. -/
theorem monotoneQTranslation_ge_of_le {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) (hmono : MonotoneOnQ g)
    {q r : ℚ} (hq : β ≤ (q : ℝ)) (hr : r ∈ g q) :
    α ≤ (r : ℝ) := by
  rcases le_or_gt β 0 with hβ | hβ
  · rw [hg.eq_zero_of_nonpos hβ]
    exact Rat.cast_nonneg.mpr (hg.range_bounds hr).1
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, _, hlim⟩ := hg.exists_delta_lt hβ (sub_pos.mpr hlt)
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (sub_lt_self β hδ)
    obtain ⟨rp, hrp, _, hrp_gap⟩ := hlim p hp_lo hp_hi
    have hrp_le_real : (rp : ℝ) ≤ (r : ℝ) :=
      Rat.cast_le.mpr (hmono (Rat.cast_le.mp (hp_hi.le.trans hq)) rp hrp r hr)
    linarith

/-- Explicit counterexample showing that for a monotone $\mathbb{Q}$-translation function $g$
from $\beta$ to $\alpha$ and $q \ge \beta$ in $\mathrm{dom}(g)$, the literal bound
$g(q) \ge \beta$ fails ($\alpha = 1/4$, $\beta = 3/4$, $g(q) = q/3$ on $[0, 1)$, $q = 3/4$). -/
theorem counterexample_monotoneQTranslation_ge_beta :
    ∃ (g : ℚ →. ℚ) (β α : ℝ) (q r : ℚ),
      0 < β ∧ β ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧
      IsQTranslationFun g β α ∧ MonotoneOnQ g ∧
      β ≤ (q : ℝ) ∧ r ∈ g q ∧ ¬ (β ≤ (r : ℝ)) := by
  let gRaw : ℚ →. ℚ := fun p : ℚ ↦ Part.some (p / 3)
  refine ⟨restrictUnitQ gRaw, 3 / 4, 1 / 4, 3 / 4, 1 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, by norm_num⟩
  · have hg_part : Partrec (restrictUnitQ gRaw) :=
      partrec_restrictUnitQ (computable_rat_div.comp Computable.id (Computable.const 3)).partrec
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro p s hs
      rw [mem_restrictUnitQ_iff, Part.mem_some_iff] at hs
      rcases hs with ⟨⟨hp0, hp1⟩, rfl⟩
      exact ⟨hp0, hp1, by linarith, by linarith⟩
    · intro p hp
      have hp1 : p < 1 :=
        Rat.cast_lt.mp (by simpa using hp.2.trans (by norm_num : (3 / 4 : ℝ) < 1))
      refine ⟨p / 3, mem_restrictUnitQ_iff.mpr ⟨⟨hp.1, hp1⟩, Part.mem_some (p / 3)⟩, ?_⟩
      push_cast; linarith [hp.2]
    · have hlim : Filter.Tendsto (fun x : ℝ ↦ x / 3)
          (nhdsWithin (3 / 4 : ℝ) (Set.Iio (3 / 4 : ℝ))) (𝓝 ((3 / 4 : ℝ) / 3)) :=
        (continuousAt_id.div_const 3).tendsto.mono_left nhdsWithin_le_nhds
      rw [show (3 / 4 : ℝ) / 3 = 1 / 4 by norm_num] at hlim
      refine (hlim.comp Filter.tendsto_comap).congr' (Filter.eventually_comap.mpr
        (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio (by norm_num : (0 : ℝ) < 3 / 4)) ?_))
      rintro x ⟨hx0, hx1⟩ p rfl
      have hp0 : 0 ≤ p := Rat.cast_nonneg.mp hx0.le
      have hp1 : p < 1 :=
        Rat.cast_lt.mp (by simpa using hx1.trans (by norm_num : (3 / 4 : ℝ) < 1))
      dsimp only [Function.comp_apply]
      rw [evalOrZero_of_mem (mem_restrictUnitQ_iff.mpr ⟨⟨hp0, hp1⟩, Part.mem_some (p / 3)⟩)]
      push_cast; rfl
  · intro p₁ p₂ hp s₁ hs₁ s₂ hs₂
    rw [mem_restrictUnitQ_iff, Part.mem_some_iff] at hs₁ hs₂
    rw [hs₁.2, hs₂.2]; linarith
  · rw [mem_restrictUnitQ_iff, Part.mem_some_iff]; norm_num

/-- If $g$ is a monotone $\mathbb{Q}$-translation function from $\beta$ to $\alpha$ and
$(q_n)$ is a sequence in $\mathrm{LC}(\beta)$ with $\lim_{n \to \infty} g(q_n) = \alpha$,
then $\lim_{n \to \infty} q_n = \beta$. -/
theorem monotoneQTranslation_tendsto_of_tendsto {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) (hmono : MonotoneOnQ g) {q : ℕ → ℚ}
    (hq_mem : ∀ n : ℕ, q n ∈ leftCut β)
    (hg_tend : Filter.Tendsto (fun n : ℕ ↦ (evalOrZero (g (q n)) : ℝ)) Filter.atTop (𝓝 α)) :
    Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (𝓝 β) := by
  have hβ : 0 < β := (Rat.cast_nonneg.mpr (hq_mem 0).1).trans_lt (hq_mem 0).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (sub_lt_self β (lt_min hε hβ))
  have hp0 : 0 ≤ p := Rat.cast_nonneg.mp (by linarith [min_le_right ε β] : (0 : ℝ) ≤ p)
  obtain ⟨rp, hrp, hrp_lt⟩ := hg.exists_mem_lt ⟨hp0, hp_hi⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg_tend.eventually (lt_mem_nhds hrp_lt))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨rn, hrn, _⟩ := hg.exists_mem_lt (hq_mem n)
  have hrp_rn : (rp : ℝ) < (rn : ℝ) := by
    have hval := hN n hn
    rwa [evalOrZero_of_mem hrn] at hval
  have hp_lt_qn : p < q n := by
    by_contra hle
    exact (not_lt_of_ge (Rat.cast_le.mpr (hmono (le_of_not_gt hle) rn hrn rp hrp))) hrp_rn
  rw [Real.dist_eq, abs_lt]
  have h1 : (p : ℝ) < (q n : ℝ) := Rat.cast_lt.mpr hp_lt_qn
  have h2 : (q n : ℝ) < β := (hq_mem n).2
  have h3 : min ε β ≤ ε := min_le_left ε β
  exact ⟨by linarith, by linarith⟩

private lemma exists_monotoneQTranslation_of_leftce {x y : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hlx : IsLeftComputableReal x) (hly : IsLeftComputableReal y) :
    ∃ g : ℚ →. ℚ, IsQTranslationFun g x y ∧ MonotoneOnQ g := by
  obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hly
  obtain ⟨bRaw, hbRaw_comp, hbRaw_strict, hbRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlx
  obtain ⟨a, ha0, ha_comp, ha_strict, ha_tend, ha_lt⟩ :=
    strictMono_shift_prepend_zero hy.1 haRaw_comp haRaw_strict haRaw_tend
  obtain ⟨b, hb0, hb_comp, hb_strict, hb_tend, hb_lt⟩ :=
    strictMono_shift_prepend_zero hx.1 hbRaw_comp hbRaw_strict hbRaw_tend
  let idxPart : ℚ →. ℕ := fun q ↦ Nat.rfind fun m : ℕ ↦ Part.some (decide (q ≤ b m))
  let gRaw : ℚ →. ℚ := fun q ↦ (idxPart q).map a
  have hidx_comp : Partrec idxPart := Partrec.rfind
    (computable_ratLe_bool.comp Computable.fst (hb_comp.comp Computable.snd)).partrec
  have hg_part : Partrec (restrictUnitQ gRaw) :=
    partrec_restrictUnitQ (hidx_comp.map (ha_comp.comp Computable.snd).to₂)
  have hmem_g : ∀ {q r : ℚ}, r ∈ restrictUnitQ gRaw q ↔
      0 ≤ q ∧ q < 1 ∧ ∃ m : ℕ, q ≤ b m ∧ (∀ k < m, b k < q) ∧ r = a m := by
    intro q r; rw [mem_restrictUnitQ_iff]; dsimp only [gRaw, idxPart]; rw [Part.mem_map_iff]
    simp only [mem_rfind_bool_iff, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
    exact ⟨fun ⟨⟨hq0, hq1⟩, m, ⟨h1, h2⟩, hEq⟩ ↦ ⟨hq0, hq1, m, h1, h2, hEq.symm⟩,
      fun ⟨hq0, hq1, m, h1, h2, hEq⟩ ↦ ⟨⟨hq0, hq1⟩, m, ⟨h1, h2⟩, hEq.symm⟩⟩
  have hq_idx : ∀ {q : ℚ}, (q : ℝ) < x → ∃ m : ℕ, q ≤ b m ∧ ∀ k < m, b k < q := by
    intro q hq; obtain ⟨M, hM⟩ := (hb_tend.eventually (lt_mem_nhds hq)).exists
    obtain ⟨m, hm_mem⟩ := exists_mem_rfind_bool (p := fun k : ℕ ↦ decide (q ≤ b k))
      ⟨M, by simp [(Rat.cast_lt.mp hM).le]⟩
    rw [mem_rfind_bool_iff] at hm_mem
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hm_mem
    exact ⟨m, hm_mem⟩
  have hg_trans : IsQTranslationFun (restrictUnitQ gRaw) x y := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro q r hr; rw [hmem_g] at hr; obtain ⟨hq0, hq1, m, _, _, rfl⟩ := hr
      exact ⟨hq0, hq1, ha0 ▸ ha_strict.monotone (Nat.zero_le m),
        Rat.cast_lt.mp (by simpa using (ha_lt m).trans_le hy.2)⟩
    · intro q hq
      have hq1 : q < 1 := Rat.cast_lt.mp (by simpa using hq.2.trans_le hx.2)
      obtain ⟨m, h1, h2⟩ := hq_idx hq.2
      exact ⟨a m, hmem_g.mpr ⟨hq.1, hq1, m, h1, h2, rfl⟩, ha_lt m⟩
    · rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨M, hM⟩ := (ha_tend.eventually (lt_mem_nhds (sub_lt_self y hε))).exists
      refine Filter.eventually_comap.mpr
        (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio (hb_lt M)) ?_)
      rintro z ⟨hlo, hhi⟩ q rfl
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((Rat.cast_nonneg.mpr (hb0 ▸ hb_strict.monotone
        (Nat.zero_le M))).trans hlo.le)
      have hq1 : q < 1 := Rat.cast_lt.mp (by simpa using hhi.trans_le hx.2)
      obtain ⟨m, h1, h2⟩ := hq_idx hhi
      rw [evalOrZero_of_mem (hmem_g.mpr ⟨hq0, hq1, m, h1, h2, rfl⟩), Real.dist_eq, abs_lt]
      have hMm : M ≤ m := by
        by_contra hmM; have hq_gt : b M < q := Rat.cast_lt.mp hlo
        linarith [hb_strict (Nat.lt_of_not_ge hmM)]
      exact ⟨by linarith [hM.trans_le (Rat.cast_le.mpr (ha_strict.monotone hMm))],
        by linarith [ha_lt m]⟩
  have hmono_g : MonotoneOnQ (restrictUnitQ gRaw) := by
    intro p q hpq rp hrp rq hrq; rw [hmem_g] at hrp hrq
    obtain ⟨_, _, mp, _, hminp, rfl⟩ := hrp; obtain ⟨_, _, mq, hqmq, _, rfl⟩ := hrq
    have hmpq : mp ≤ mq := by by_contra hqp; linarith [hminp mq (Nat.lt_of_not_ge hqp)]
    exact ha_strict.monotone hmpq
  exact ⟨restrictUnitQ gRaw, hg_trans, hmono_g⟩

private def optAnyBetween (o : Option ℚ) (lu : ℚ × ℚ) : Bool :=
  Option.casesOn o false fun r ↦ decide (lu.1 < r) && decide (r < lu.2)

private lemma computable_optAnyBetween : Computable₂ optAnyBetween :=
  Computable₂.mk <| Computable.option_casesOn Computable.fst (Computable.const false)
    (Primrec.and.to_comp.comp
      (computable_ratLt_bool.comp
        (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
      (computable_ratLt_bool.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂

/-- For left-c.e. $\alpha \in (0, 1]$ and $\beta \in (0, 1]$, the following are equivalent:
(i) $\beta$ is left-c.e.;
(ii) there exists a monotone $\mathbb{Q}$-translation function from $\alpha$ to $\beta$;
(iii) there exists a monotone $\mathbb{Q}$-translation function from $\beta$ to $\alpha$. -/
theorem leftce_standalone_equivalence_monotone {α β : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hlα : IsLeftComputableReal α) :
    [IsLeftComputableReal β,
      ∃ g : ℚ →. ℚ, IsQTranslationFun g α β ∧ MonotoneOnQ g,
      ∃ g : ℚ →. ℚ, IsQTranslationFun g β α ∧ MonotoneOnQ g].TFAE := by
  tfae_have 1 → 2 := fun hlβ ↦ exists_monotoneQTranslation_of_leftce hα hβ hlα hlβ
  tfae_have 1 → 3 := fun hlβ ↦ exists_monotoneQTranslation_of_leftce hβ hα hlβ hlα
  tfae_have 2 → 1 := by
    rintro ⟨g, hg, hmono⟩
    obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
      isLeftComputableReal_iff_strictMono.mp hlα
    obtain ⟨a, ha0, ha_comp, ha_strict, ha_tend, ha_lt⟩ :=
      strictMono_shift_prepend_zero hα.1 haRaw_comp haRaw_strict haRaw_tend
    have ha_cut : ∀ n : ℕ, a n ∈ leftCut α := fun n ↦
      ⟨ha0 ▸ ha_strict.monotone (Nat.zero_le n), ha_lt n⟩
    have hdom : ∀ n : ℕ, (g (a n)).Dom := fun n ↦ (hg.exists_mem_lt (ha_cut n)).choose_spec.1.fst
    let b : ℕ → ℚ := fun n ↦ (g (a n)).get (hdom n)
    have hb_comp : Computable b :=
      Partrec.of_eq_tot (hg.1.comp ha_comp) fun n ↦ Part.get_mem (hdom n)
    have hb_mono : Monotone b := fun m n hmn ↦
      hmono (ha_strict.monotone hmn) _ (Part.get_mem (hdom m)) _ (Part.get_mem (hdom n))
    have hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, _, hlim⟩ := hg.exists_delta_lt hα.1 hε
      obtain ⟨N, hN⟩ := (ha_tend.eventually (lt_mem_nhds (sub_lt_self α hδ))).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨r, hr, _, hr_gap⟩ :=
        hlim (a n) (hN.trans_le (Rat.cast_le.mpr (ha_strict.monotone hn))) (ha_lt n)
      have hb_eq : b n = r := Part.mem_unique (Part.get_mem (hdom n)) hr
      rw [hb_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hg.lt_of_mem (ha_cut n) hr]⟩
    exact isLeftComputableReal_iff.mpr ⟨b, hb_comp, hb_mono, hb_tend⟩
  tfae_have 3 → 1 := by
    rintro ⟨g, hg, hmono⟩
    obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
      isLeftComputableReal_iff_strictMono.mp hlα
    obtain ⟨a, _, ha_comp, ha_strict, ha_tend, ha_lt⟩ :=
      strictMono_shift_prepend_zero hα.1 haRaw_comp haRaw_strict haRaw_tend
    obtain ⟨step, hstep_comp, hstep_sound, hstep_compl⟩ := exists_computable_stage_of_partrec hg.1
    let decodeTriple : ℕ → (ℚ × ℕ) × ℕ := Denumerable.ofNat ((ℚ × ℕ) × ℕ)
    let goodNext : ℕ → ℚ → ℕ → Bool := fun n qPrev code ↦
      let p := decodeTriple code
      decide (qPrev < p.1.1) && optAnyBetween (step p.1.2 p.1.1) (a n, a p.2)
    have hgood_comp : Computable fun p : (ℕ × ℚ) × ℕ ↦ goodNext p.1.1 p.1.2 p.2 := by
      have hp : Computable fun p : (ℕ × ℚ) × ℕ ↦ decodeTriple p.2 :=
        (Computable.ofNat ((ℚ × ℕ) × ℕ)).comp Computable.snd
      have hq := Computable.fst.comp (Computable.fst.comp hp)
      exact Primrec.and.to_comp.comp
        (computable_ratLt_bool.comp (Computable.snd.comp Computable.fst) hq)
        (computable_optAnyBetween.comp
          (hstep_comp.comp (Computable.snd.comp (Computable.fst.comp hp)) hq)
          ((ha_comp.comp (Computable.fst.comp Computable.fst)).pair
            (ha_comp.comp (Computable.snd.comp hp))))
    have hex_next : ∀ n : ℕ, ∀ qPrev : ℚ, qPrev ∈ leftCut β →
        ∃ code : ℕ, goodNext n qPrev code = true := by
      intro n qPrev hqPrev
      obtain ⟨δ, hδ, _, hlim⟩ := hg.exists_delta_lt hβ.1 (sub_pos.mpr (ha_lt n))
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hqPrev.2 (sub_lt_self β hδ))
      have hq_gt : qPrev < q := Rat.cast_lt.mp ((le_max_left _ _).trans_lt hq_lo)
      obtain ⟨r, hr, _, hr_gap⟩ := hlim q ((le_max_right _ _).trans_lt hq_lo) hq_hi
      have har : a n < r := Rat.cast_lt.mp ((sub_lt_sub_iff_left α).mp hr_gap)
      obtain ⟨s, hs⟩ := hstep_compl q r hr
      have hev_j : ∀ᶠ j : ℕ in Filter.atTop, (r : ℝ) < (a j : ℝ) :=
        ha_tend.eventually (lt_mem_nhds (hg.lt_of_mem ⟨hqPrev.1.trans hq_gt.le, hq_hi⟩ hr))
      obtain ⟨j, hj⟩ := hev_j.exists
      have hrj : r < a j := Rat.cast_lt.mp hj
      refine ⟨@Encodable.encode ((ℚ × ℕ) × ℕ) Primcodable.toEncodable ((q, s), j), ?_⟩
      have hdec : decodeTriple
          (@Encodable.encode ((ℚ × ℕ) × ℕ) Primcodable.toEncodable ((q, s), j)) = ((q, s), j) :=
        Denumerable.ofNat_encode _
      simp only [goodNext, hdec, Bool.and_eq_true, decide_eq_true_eq]
      simp [optAnyBetween, Option.mem_def.mp hs, hq_gt, har, hrj]
    have hstep_comp_q : Computable fun p : (ℕ × ℚ) × ℕ ↦ (decodeTriple p.2).1.1 :=
      Computable.fst.comp (Computable.fst.comp
        ((Computable.ofNat ((ℚ × ℕ) × ℕ)).comp Computable.snd))
    have hinv_step : ∀ n qPrev code, qPrev ∈ leftCut β → goodNext n qPrev code = true →
        (decodeTriple code).1.1 ∈ leftCut β := by
      intro n qPrev code hqPrev hgood
      simp only [goodNext, Bool.and_eq_true, decide_eq_true_eq] at hgood
      let qNext := (decodeTriple code).1.1
      cases hs_eq : step (decodeTriple code).1.2 qNext with
      | none => simp [qNext, optAnyBetween, hs_eq] at hgood
      | some r =>
        simp only [qNext, optAnyBetween, hs_eq, Bool.and_eq_true, decide_eq_true_eq] at hgood
        have hr_g : r ∈ g qNext := hstep_sound _ _ _ hs_eq
        have hr_lt_alpha : (r : ℝ) < α := (Rat.cast_lt.mpr hgood.2.2).trans (ha_lt _)
        have hq_lt_beta : (qNext : ℝ) < β := by
          by_contra hle; linarith [monotoneQTranslation_ge_of_le hg hmono (not_lt.mp hle) hr_g]
        exact ⟨hqPrev.1.trans hgood.1.le, hq_lt_beta⟩
    obtain ⟨qSeq, _, hqSeq_comp, hqSeq_prop⟩ :=
      computable_rfind_iter (0 : ℚ) goodNext (fun _ _ code ↦ (decodeTriple code).1.1)
        hgood_comp hstep_comp_q (· ∈ leftCut β) ⟨le_rfl, by simpa using hβ.1⟩ hex_next hinv_step
    have hqSeq_cut : ∀ n : ℕ, qSeq n ∈ leftCut β := fun n ↦ (hqSeq_prop n).1
    have hqSeq_step : ∀ n : ℕ,
        qSeq n < qSeq (n + 1) ∧ (a n : ℝ) < (evalOrZero (g (qSeq (n + 1))) : ℝ) := by
      intro n; obtain ⟨code, hgood, hnext_eq⟩ := (hqSeq_prop n).2
      simp only [goodNext, Bool.and_eq_true, decide_eq_true_eq] at hgood
      cases hs_eq : step (decodeTriple code).1.2 (decodeTriple code).1.1 with
      | none => simp [optAnyBetween, hs_eq] at hgood
      | some r =>
        simp only [optAnyBetween, hs_eq, Bool.and_eq_true, decide_eq_true_eq] at hgood
        have hr_g : r ∈ g (qSeq (n + 1)) := by rw [hnext_eq]; exact hstep_sound _ _ _ hs_eq
        refine ⟨hnext_eq ▸ hgood.1, ?_⟩
        rw [evalOrZero_of_mem hr_g]; exact Rat.cast_lt.mpr hgood.2.1
    have hg_tend : Filter.Tendsto (fun n : ℕ ↦ (evalOrZero (g (qSeq n)) : ℝ))
        Filter.atTop (𝓝 α) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha_tend tendsto_const_nhds
        (fun n ↦ (hqSeq_step n).2.le) (fun n ↦ ?_)
      obtain ⟨r, hr, hr_lt⟩ := hg.exists_mem_lt (hqSeq_cut (n + 1))
      rw [evalOrZero_of_mem hr]; exact hr_lt.le
    exact isLeftComputableReal_iff.mpr ⟨qSeq, hqSeq_comp,
      (strictMono_nat_of_lt_succ fun n ↦ (hqSeq_step n).1).monotone,
      monotoneQTranslation_tendsto_of_tendsto hg hmono hqSeq_cut hg_tend⟩
  tfae_finish

/-- Downward closure of left-c.e. reals under Solovay reducibility $\le_{\mathrm{S}}$. -/
theorem leftce_downward_closed_solovay {α β : ℝ}
    (hlβ : IsLeftComputableReal β) (hS : SolovayReducible α β) :
    IsLeftComputableReal α := by
  obtain ⟨g, hg, c, hsol⟩ := hS
  rcases le_or_gt β 0 with hβ | hβ
  · rw [hg.eq_zero_of_nonpos hβ]
    simpa using isLeftComputableReal_ratCast 0
  · obtain ⟨bRaw, hbRaw_comp, hbRaw_strict, hbRaw_tend⟩ :=
      isLeftComputableReal_iff_strictMono.mp hlβ
    obtain ⟨b, hb0, hb_comp, hb_strict, hb_tend, hb_lt⟩ :=
      strictMono_shift_prepend_zero hβ hbRaw_comp hbRaw_strict hbRaw_tend
    have hb_cut : ∀ n : ℕ, b n ∈ leftCut β := fun n ↦
      ⟨hb0 ▸ hb_strict.monotone (Nat.zero_le n), hb_lt n⟩
    have hdom : ∀ n : ℕ, (g (b n)).Dom := fun n ↦ (hg.exists_mem_lt (hb_cut n)).choose_spec.1.fst
    let r : ℕ → ℚ := fun n ↦ (g (b n)).get (hdom n)
    have hr_comp : Computable r :=
      Partrec.of_eq_tot (hg.1.comp hb_comp) fun n ↦ Part.get_mem (hdom n)
    have hr_lt : ∀ n : ℕ, (r n : ℝ) < α := fun n ↦ hg.lt_of_mem (hb_cut n) (Part.get_mem (hdom n))
    have hr_tend : Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop (𝓝 α) := by
      have hlo : Filter.Tendsto (fun n ↦ α - c * (β - (b n : ℝ))) Filter.atTop (𝓝 α) := by
        simpa using (tendsto_const_nhds (x := α)).sub
          (((tendsto_const_nhds (x := β)).sub hb_tend).const_mul c)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ (hr_lt n).le)
      linarith [hsol (b n) (hb_cut n) (r n) (Part.get_mem (hdom n))]
    have ha_tend : Filter.Tendsto (fun n ↦ (ratRunningMax r n : ℝ)) Filter.atTop (𝓝 α) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hr_tend tendsto_const_nhds
        (fun n ↦ Rat.cast_le.mpr (le_ratRunningMax r n))
        (fun n ↦ (ratRunningMax_lt_of_forall_lt hr_lt n).le)
    exact isLeftComputableReal_iff.mpr ⟨ratRunningMax r, computable_ratRunningMax hr_comp,
      monotone_ratRunningMax r, ha_tend⟩

/-- Unconditional downward closure of left-c.e. reals under $\le_{\mathrm{S}}^{\mathrm{m}}$. -/
theorem leftce_downward_closed_monotone {α β : ℝ}
    (hlβ : IsLeftComputableReal β) (hm : MonotoneSolovayReducible α β) :
    IsLeftComputableReal α :=
  leftce_downward_closed_solovay hlβ hm.solovayReducible

/-- Upward closure of left-c.e. reals under $\le_{\mathrm{S}}^{\mathrm{m}}$ for $\beta \ge 0$. -/
theorem leftce_upward_closed_monotone {α β : ℝ}
    (hβ : 0 ≤ β) (hlα : IsLeftComputableReal α) (hm : MonotoneSolovayReducible α β) :
    IsLeftComputableReal β := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa using isLeftComputableReal_ratCast 0
  · obtain ⟨g, ⟨hg, _⟩, hmono⟩ := hm
    obtain ⟨hα_Ioc, hβ_Ioc⟩ := hg.mem_Ioc_of_pos hβ_pos
    exact ((leftce_standalone_equivalence_monotone hα_Ioc hβ_Ioc hlα).out 3 1 :
      (∃ g : ℚ →. ℚ, IsQTranslationFun g β α ∧ MonotoneOnQ g) ↔
        IsLeftComputableReal β).mp ⟨g, hg, hmono⟩

/-- For $\beta \ge 0$, left-c.e. reals are closed both downwards and upwards under
$\le_{\mathrm{S}}^{\mathrm{m}}$. -/
theorem leftce_closed_monotone {α β : ℝ}
    (hβ : 0 ≤ β) (hm : MonotoneSolovayReducible α β) :
    (IsLeftComputableReal β → IsLeftComputableReal α) ∧
      (IsLeftComputableReal α → IsLeftComputableReal β) :=
  ⟨fun hlβ ↦ leftce_downward_closed_monotone hlβ hm,
    fun hlα ↦ leftce_upward_closed_monotone hβ hlα hm⟩

private lemma countable_isLeftComputableReal :
    Set.Countable {x : ℝ | IsLeftComputableReal x} := by
  classical
  let natOrZero : Part ℕ → ℕ := fun p ↦ if h : p.Dom then p.get h else 0
  let seqOfCode : Nat.Partrec.Code → ℕ → ℝ := fun c n ↦
    ((Denumerable.ofNat ℚ (natOrZero (c.eval n)) : ℚ) : ℝ)
  have hex_code : ∀ x ∈ {x : ℝ | IsLeftComputableReal x},
      ∃ c : Nat.Partrec.Code, Filter.Tendsto (seqOfCode c) Filter.atTop (𝓝 x) := by
    rintro x hx
    obtain ⟨a, ha, _, htend⟩ := isLeftComputableReal_iff.mp hx
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp ha
    refine ⟨c, htend.congr fun n ↦ ?_⟩
    have hmem : encodeRat (a n) ∈ c.eval n := by rw [hc]; simp [encodeRat]
    have hval : natOrZero (c.eval n) = encodeRat (a n) := by
      dsimp only [natOrZero]; split_ifs with h
      · exact Part.get_eq_of_mem hmem h
      · exact False.elim (h hmem.fst)
    dsimp only [seqOfCode]; rw [hval, ofNat_encodeRat]
  choose codeOf hcodeOf using hex_code
  refine Set.countable_iff_exists_injective.mpr
    ⟨fun x ↦ Encodable.encode (codeOf x.1 x.2), fun x y hxy ↦ ?_⟩
  have hcode_eq : codeOf x.1 x.2 = codeOf y.1 y.2 := Encodable.encode_injective hxy
  have hx := hcodeOf x.1 x.2; have hy := hcodeOf y.1 y.2
  rw [hcode_eq] at hx; exact Subtype.ext (tendsto_nhds_unique hx hy)

private lemma exists_unitRat_enum :
    ∃ q : ℕ → ℚ, Computable q ∧ Function.Injective q ∧
      ∀ r : ℚ, (0 ≤ r ∧ r < 1) ↔ ∃ n : ℕ, q n = r := by
  let S : Set ℕ := {k : ℕ | 0 ≤ Denumerable.ofNat ℚ k ∧ Denumerable.ofNat ℚ k < 1}
  have hS_re : REPred (· ∈ S) := by
    have hpred : ComputablePred fun p : ℕ × ℕ ↦
        0 ≤ Denumerable.ofNat ℚ p.1 ∧ Denumerable.ofNat ℚ p.1 < 1 :=
      ComputablePred.computable_iff.mpr
        ⟨_, computable_unitRatBool.comp ((Computable.ofNat ℚ).comp Computable.fst),
          funext fun p ↦ propext (by simp)⟩
    exact (ComputablePred.rePred_exists
      (p := fun k (_ : ℕ) ↦ 0 ≤ Denumerable.ofNat ℚ k ∧ Denumerable.ofNat ℚ k < 1)
      hpred).of_eq fun k ↦ by simp [S]
  have hS_inf : S.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ encodeRat (1 / ((n : ℚ) + 2))) ?_ ?_
    · intro m n hmn
      have h := congrArg (Denumerable.ofNat ℚ) hmn
      rw [ofNat_encodeRat, ofNat_encodeRat] at h
      have heq : (m : ℚ) + 2 = (n : ℚ) + 2 := by
        calc (m : ℚ) + 2 = (1 / ((m : ℚ) + 2))⁻¹ := by simp
          _ = (1 / ((n : ℚ) + 2))⁻¹ := by rw [h]
          _ = (n : ℚ) + 2 := by simp
      exact Nat.cast_injective (by linarith : (m : ℚ) = (n : ℚ))
    · intro n
      change 0 ≤ Denumerable.ofNat ℚ (encodeRat (1 / ((n : ℚ) + 2))) ∧
        Denumerable.ofNat ℚ (encodeRat (1 / ((n : ℚ) + 2))) < 1
      rw [ofNat_encodeRat]
      have hn_pos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
      exact ⟨by positivity,
        (div_lt_one hn_pos).mpr (by linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)])⟩
  obtain ⟨e, he_comp, he_inj, he_range⟩ :=
    exists_computable_injective_range_of_rePred_infinite hS_re hS_inf
  let q : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (e n)
  refine ⟨q, (Computable.ofNat ℚ).comp he_comp, fun m n hmn ↦ ?_, fun r ↦ ?_⟩
  · have h := congrArg (@Encodable.encode ℚ Denumerable.toEncodable) hmn
    dsimp only [q] at h; rw [Denumerable.encode_ofNat, Denumerable.encode_ofNat] at h
    exact he_inj h
  · constructor
    · intro hr
      have hrS : encodeRat r ∈ S := by
        change 0 ≤ Denumerable.ofNat ℚ (encodeRat r) ∧ Denumerable.ofNat ℚ (encodeRat r) < 1
        rwa [ofNat_encodeRat]
      obtain ⟨n, hn⟩ := he_range.symm ▸ hrS
      exact ⟨n, by dsimp only [q]; rw [hn, ofNat_encodeRat]⟩
    · rintro ⟨n, rfl⟩; have hen : e n ∈ S := he_range ▸ ⟨n, rfl⟩; exact hen

/-- There exists a non-left-c.e. real $\beta \in (0, 1)$ such that $1 \le_{\mathrm{S}} \beta$. -/
theorem one_solovay_reducible_to_nonleftce :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, ¬ IsLeftComputableReal β ∧ SolovayReducible 1 β := by
  obtain ⟨q, hq_comp, hq_inj, hq_range⟩ := exists_unitRat_enum
  let wReal : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(2 * (n + 1) : ℤ))
  let wRat : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (-(2 * (n + 1) : ℤ))
  have hw_cast : ∀ n : ℕ, (wRat n : ℝ) = wReal n := fun n ↦ by dsimp [wRat, wReal]; push_cast; rfl
  have hw_pos : ∀ n : ℕ, 0 < wReal n := fun n ↦ by positivity
  have hw_le : ∀ n : ℕ, wReal n ≤ 1 / 4 := fun n ↦ by
    dsimp only [wReal]
    rw [zpow_neg, show (2 * (n + 1) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by omega, zpow_natCast,
      inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 4 : ℝ)⁻¹ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * (n + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum_w : HasSum wReal (1 / 3 : ℝ) := by
    have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
      (by positivity) (by norm_num)).mul_left (1 / 4 : ℝ)
    have heq : (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) = wReal := by
      funext n; dsimp only [wReal]
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [heq] at hgeo; convert hgeo using 1; norm_num
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (q n : ℝ) ((q n : ℝ) + wReal n)
  have hvol_U : volume (⋃ n : ℕ, I n) ≤ ENNReal.ofReal (1 / 3) := by
    calc volume (⋃ n : ℕ, I n) ≤ ∑' n : ℕ, volume (I n) := measure_iUnion_le I
      _ = ∑' n : ℕ, ENNReal.ofReal (wReal n) :=
          tsum_congr fun n ↦ by rw [Real.volume_Icc, add_sub_cancel_left]
      _ = ENNReal.ofReal (∑' n : ℕ, wReal n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hw_pos n).le) hsum_w.summable).symm
      _ = ENNReal.ofReal (1 / 3) := by rw [hsum_w.tsum_eq]
  let Bad : Set ℝ := (⋃ n : ℕ, I n) ∪ {x : ℝ | IsLeftComputableReal x}
  have hvol_Bad : volume Bad ≤ ENNReal.ofReal (1 / 3) := (measure_union_le _ _).trans
    (by rw [countable_isLeftComputableReal.measure_zero volume, add_zero]; exact hvol_U)
  have hnot_sub : ¬ (Set.Ioo (0 : ℝ) 1 ⊆ Bad) := by
    intro hsub
    have hle : ENNReal.ofReal (1 - 0) ≤ ENNReal.ofReal (1 / 3) := by
      rw [← Real.volume_Ioo]; exact (measure_mono hsub).trans hvol_Bad
    rw [sub_zero, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle; linarith
  obtain ⟨β, hβ_Ioo, hβ_not_Bad⟩ := Set.not_subset.mp hnot_sub
  have hβ_not_lce : ¬ IsLeftComputableReal β := fun h ↦ hβ_not_Bad (Or.inr h)
  have hβ_not_I : ∀ n : ℕ, β ∉ I n := fun n hn ↦ hβ_not_Bad (Or.inl (Set.mem_iUnion.mpr ⟨n, hn⟩))
  let idxOfRat : ℚ →. ℕ := fun r ↦ Nat.rfind fun n : ℕ ↦ Part.some (decide (q n = r))
  let g : ℚ →. ℚ := fun r ↦ (idxOfRat r).map fun n ↦ 1 - wRat n
  have hidx_part : Partrec idxOfRat :=
    Partrec.rfind (Computable₂.mk <| (Primrec.eq.decide.to_comp.comp
      (Computable.encode.comp (hq_comp.comp Computable.snd))
      (Computable.encode.comp Computable.fst)).of_eq fun p ↦ by simp).partrec₂
  have hg_part : Partrec g :=
    hidx_part.map (computable_rat_sub.comp (Computable.const (1 : ℚ))
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (primrec_int_neg.to_comp.comp (primrec_int_mul.to_comp.comp (Computable.const (2 : ℤ))
          (primrec_int_ofNat.to_comp.comp (Computable.succ.comp Computable.snd)))))).to₂
  have hmem_g : ∀ {r v : ℚ}, v ∈ g r ↔ ∃ n : ℕ, q n = r ∧ v = 1 - wRat n := by
    intro r v; dsimp only [g, idxOfRat]; rw [Part.mem_map_iff]
    simp only [mem_rfind_bool_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun ⟨n, ⟨hn, _⟩, hEq⟩ ↦ ⟨n, hn, hEq.symm⟩,
      fun ⟨n, hn, hEq⟩ ↦ ⟨n, ⟨hn, fun m hm heq ↦ (ne_of_lt hm) (hq_inj (heq.trans hn.symm))⟩,
        hEq.symm⟩⟩
  have hg_trans : IsQTranslationFun g β 1 := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro r v hv; rw [hmem_g] at hv; obtain ⟨n, rfl, rfl⟩ := hv
      obtain ⟨hq0, hq1⟩ := (hq_range (q n)).mpr ⟨n, rfl⟩
      have hw_rat_pos : 0 < wRat n := Rat.cast_pos (K := ℝ).mp (hw_cast n ▸ hw_pos n)
      have hw_rat_le : wRat n ≤ 1 / 4 := by
        rw [← Rat.cast_le (K := ℝ)]; push_cast; rw [hw_cast n]; exact hw_le n
      exact ⟨hq0, hq1, by linarith, by linarith⟩
    · intro r hr
      have hr1 : r < 1 := Rat.cast_lt.mp (by simpa using hr.2.trans hβ_Ioo.2)
      obtain ⟨n, hn⟩ := (hq_range r).mp ⟨hr.1, hr1⟩
      refine ⟨1 - wRat n, hmem_g.mpr ⟨n, hn, rfl⟩, ?_⟩
      push_cast; rw [hw_cast n]; linarith [hw_pos n]
    · rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := (hsum_w.summable.tendsto_atTop_zero.eventually (gt_mem_nhds hε)).exists
      let Sfin : Finset ℕ := Finset.range (N + 1)
      have hSfin : Sfin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      let δ₀ : ℝ := Sfin.inf' hSfin fun k ↦ |β - (q k : ℝ)|
      have hδ₀_pos : 0 < δ₀ := by
        dsimp only [δ₀]; rw [Finset.lt_inf'_iff]; intro k _; rw [abs_pos, sub_ne_zero]
        exact fun heq ↦ hβ_not_I k (heq ▸ ⟨le_rfl, le_add_of_nonneg_right (hw_pos k).le⟩)
      refine Filter.eventually_comap.mpr (Filter.Eventually.mono
        (Ioo_mem_nhdsWithin_Iio (sub_lt_self β (lt_min hβ_Ioo.1 hδ₀_pos))) ?_)
      rintro x ⟨hlo, hhi⟩ r rfl
      have hr0 : 0 ≤ r := Rat.cast_nonneg.mp (by linarith [min_le_left β δ₀] : (0 : ℝ) ≤ r)
      have hr1 : r < 1 := Rat.cast_lt.mp (by simpa using hhi.trans hβ_Ioo.2)
      obtain ⟨n, hn⟩ := (hq_range r).mp ⟨hr0, hr1⟩
      rw [evalOrZero_of_mem (hmem_g.mpr ⟨n, hn, rfl⟩), Real.dist_eq]
      have hNn : N ≤ n := by
        by_contra hnN
        have hinf_le : δ₀ ≤ |β - (q n : ℝ)| := Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
        have habs : |β - (q n : ℝ)| = β - (r : ℝ) := by rw [hn, abs_of_pos (sub_pos.mpr hhi)]
        linarith [min_le_right β δ₀]
      have hw_n_le : wReal n ≤ wReal N := by
        dsimp only [wReal]; rw [zpow_neg, zpow_neg,
          show (2 * (n + 1) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by omega,
          show (2 * (N + 1) : ℤ) = ((2 * (N + 1) : ℕ) : ℤ) by omega,
          zpow_natCast, zpow_natCast, inv_le_inv₀ (by positivity) (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hsub_eq : (((1 - wRat n : ℚ) : ℝ) - 1) = -wReal n := by push_cast; rw [hw_cast n]; ring
      rw [hsub_eq, abs_neg, abs_of_pos (hw_pos n)]; exact hw_n_le.trans_lt hN
  refine ⟨β, hβ_Ioo, hβ_not_lce, g, hg_trans, 1, fun r hr v hv ↦ ?_⟩
  rw [hmem_g] at hv; obtain ⟨n, rfl, rfl⟩ := hv
  have hlt : (q n : ℝ) + wReal n < β := lt_of_not_ge fun hle ↦ hβ_not_I n ⟨hr.2.le, hle⟩
  push_cast; rw [hw_cast n]; linarith

/-- Monotone Solovay reducibility $\le_{\mathrm{S}}^{\mathrm{m}}$ is strictly stronger than
Solovay reducibility $\le_{\mathrm{S}}$ on $(0, 1]$. -/
theorem monotone_solovay_strictly_stronger :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      SolovayReducible α β ∧ ¬ MonotoneSolovayReducible α β := by
  obtain ⟨β, hβ_Ioo, hβ_not_lce, hS⟩ := one_solovay_reducible_to_nonleftce
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, β, hβ_Ioo, hS, fun hm ↦ ?_⟩
  have h1_lce : IsLeftComputableReal (1 : ℝ) := by simpa using isLeftComputableReal_ratCast 1
  exact hβ_not_lce (leftce_upward_closed_monotone hβ_Ioo.1.le h1_lce hm)

/-- Boundary counterexample at $0 \in [0, 1)$: for left-c.e. reals $\alpha = 0$ and $\beta = 1/2$,
neither a $\mathbb{Q}$-translation function from $1/2$ to $0$ nor one from $0$ to $1/2$ exists. -/
theorem counterexample_leftce_equiv_monotone_at_zero :
    (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      IsLeftComputableReal (0 : ℝ) ∧ IsLeftComputableReal (1 / 2 : ℝ) ∧
      ¬ (∃ g : ℚ →. ℚ, IsQTranslationFun g (1 / 2) 0) ∧
      ¬ (∃ g : ℚ →. ℚ, IsQTranslationFun g 0 (1 / 2)) := by
  refine ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩,
    by simpa using isLeftComputableReal_ratCast 0,
    by simpa using isLeftComputableReal_ratCast (1 / 2), ?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact lt_irrefl (0 : ℝ) (hg.mem_Ioc_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1.1
  · rintro ⟨g, hg⟩
    have h := hg.eq_zero_of_nonpos le_rfl
    norm_num at h

/-- Boundary counterexample above $1$: for left-c.e. reals $\alpha = 1/2$ and $\beta = 2$,
neither a $\mathbb{Q}$-translation function from $2$ to $1/2$ nor one from $1/2$ to $2$ exists. -/
theorem counterexample_leftce_equiv_monotone_gt_one :
    IsLeftComputableReal (1 / 2 : ℝ) ∧ IsLeftComputableReal (2 : ℝ) ∧
      ¬ (∃ g : ℚ →. ℚ, IsQTranslationFun g 2 (1 / 2)) ∧
      ¬ (∃ g : ℚ →. ℚ, IsQTranslationFun g (1 / 2) 2) := by
  refine ⟨by simpa using isLeftComputableReal_ratCast (1 / 2),
    by simpa using isLeftComputableReal_ratCast 2, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h := (hg.mem_Ioc_of_pos (by norm_num : (0 : ℝ) < 2)).2.2
    norm_num at h
  · rintro ⟨g, hg⟩
    have h := (hg.mem_Ioc_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1.2
    norm_num at h

/-- Boundary counterexample for $\beta < 0$: upward closure of left-c.e. reals under
$\le_{\mathrm{S}}^{\mathrm{m}}$ fails when $\beta < 0$ (since $\mathrm{LC}(\beta) = \emptyset$
allows $0 \le_{\mathrm{S}}^{\mathrm{m}} \beta$ for non-left-c.e. $\beta < 0$). -/
theorem counterexample_leftce_upward_closed_monotone_neg :
    ∃ α β : ℝ, β < 0 ∧ IsLeftComputableReal α ∧ ¬ IsLeftComputableReal β ∧
      MonotoneSolovayReducible α β := by
  obtain ⟨β₀, hβ₀_Ioo, hβ₀_not_lce, _⟩ := one_solovay_reducible_to_nonleftce
  let β : ℝ := β₀ - 1
  have hβ_neg : β < 0 := by dsimp [β]; linarith [hβ₀_Ioo.2]
  have hβ_not_lce : ¬ IsLeftComputableReal β := fun hlβ ↦ hβ₀_not_lce <| by
    obtain ⟨q, hq_comp, hq_mono, hq_tend⟩ := isLeftComputableReal_iff.mp hlβ
    refine isLeftComputableReal_iff.mpr ⟨fun n ↦ q n + 1,
      computable_rat_add.comp hq_comp (Computable.const 1),
      fun m n hmn ↦ by linarith [hq_mono hmn], ?_⟩
    have ht := hq_tend.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show β + 1 = β₀ by dsimp [β]; ring] at ht
    exact ht.congr fun n ↦ by push_cast; rfl
  let gEmpty : ℚ →. ℚ := fun _ ↦ Part.none
  have hg_part : Partrec gEmpty :=
    (Computable.ofOption (Computable.const (none : Option ℚ))).of_eq fun _ ↦ rfl
  have hg_trans : IsQTranslationFun gEmpty β 0 :=
    ⟨hg_part, fun _ _ hr ↦ by simp [gEmpty] at hr,
      fun q hq ↦ absurd (hq.2.trans hβ_neg) (not_lt_of_ge (Rat.cast_nonneg.mpr hq.1)),
      by simpa [gEmpty] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℚ ↦ (0 : ℝ)) _ _)⟩
  exact ⟨0, β, hβ_neg, by simpa using isLeftComputableReal_ratCast 0, hβ_not_lce,
    ⟨gEmpty, ⟨hg_trans, 1, fun _ _ _ hr ↦ by simp [gEmpty] at hr⟩,
      fun _ _ _ _ hrp _ _ ↦ by simp [gEmpty] at hrp⟩⟩

/-- Non-vacuity witness for `TotalSolovayReducible`: $1/2 \le_{\mathrm{S}}^{\mathrm{tot}} 1/2$. -/
theorem totalSolovayReducible_half :
    TotalSolovayReducible (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  let idQ : ℚ →. ℚ := Part.some
  have hg_part : Partrec (restrictUnitQ idQ) := partrec_restrictUnitQ Computable.id.partrec
  have hg_trans : IsQTranslationFun (restrictUnitQ idQ) (1 / 2) (1 / 2) := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro q r hr; rw [mem_restrictUnitQ_iff, Part.mem_some_iff] at hr
      rcases hr with ⟨⟨hq0, hq1⟩, rfl⟩; exact ⟨hq0, hq1, hq0, hq1⟩
    · intro q hq
      have hq1 : q < 1 :=
        Rat.cast_lt.mp (by simpa using hq.2.trans (by norm_num : (1 / 2 : ℝ) < 1))
      exact ⟨q, mem_restrictUnitQ_iff.mpr ⟨⟨hq.1, hq1⟩, Part.mem_some q⟩, hq.2⟩
    · have hcont : Filter.Tendsto (fun q : ℚ ↦ (q : ℝ))
          (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2 : ℝ))))
          (𝓝 (1 / 2 : ℝ)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap
      refine hcont.congr' (Filter.eventually_comap.mpr
        (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio (by norm_num : (0 : ℝ) < 1 / 2)) ?_))
      rintro x ⟨hx0, hx1⟩ q rfl
      have hp0 : 0 ≤ q := Rat.cast_nonneg.mp hx0.le
      have hp1 : q < 1 :=
        Rat.cast_lt.mp (by simpa using hx1.trans (by norm_num : (1 / 2 : ℝ) < 1))
      dsimp only [Function.comp_apply]
      rw [evalOrZero_of_mem (mem_restrictUnitQ_iff.mpr ⟨⟨hp0, hp1⟩, Part.mem_some q⟩)]
  refine ⟨restrictUnitQ idQ, ⟨hg_trans, 2, fun q hq r hr ↦ ?_⟩, fun q hq0 hq1 ↦ ?_⟩
  · rw [mem_restrictUnitQ_iff, Part.mem_some_iff] at hr; rcases hr with ⟨_, rfl⟩; linarith [hq.2]
  · exact Part.dom_iff_mem.mpr ⟨q, mem_restrictUnitQ_iff.mpr ⟨⟨hq0, hq1⟩, Part.mem_some q⟩⟩

end MonotoneSolovay

end Papers.arxiv_2410_15563
