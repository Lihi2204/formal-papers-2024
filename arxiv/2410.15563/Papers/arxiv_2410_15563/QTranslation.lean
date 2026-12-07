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

public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import Mathlib.Computability.Partrec
public import Mathlib.Data.PFun
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Computability.PartrecCode

/-!
# Rational Translation Functions and Solovay Reducibility

This module formalizes Section 1.1 and the rational reducibility definitions of Section 1.2 of
Ivan Titov's preprint *Variants of Solovay reducibility* (`arXiv:2410.15563v3`)
under standard Lean axioms:

- Left cuts `leftCut`, partial computable rational translation functions `IsQTranslationFun`,
  Solovay reducibility `SolovayReducible` ($\le_{\mathrm{S}}$), total Solovay reducibility
  `TotalSolovayReducible` ($\le_{\mathrm{S}}^{\mathrm{tot}}$), and monotone Solovay reducibility
  `MonotoneSolovayReducible` ($\le_{\mathrm{S}}^{\mathrm{m}}$).
- Lipschitz continuity on rational subsets (`LipschitzOnQ`, `lipschitzOnQ_iff_le`) and the
  characterization of Solovay reducibility on left-c.e. reals via strictly increasing Lipschitz
  $\mathbb{Q}$-translation functions (`rationalsLipschitz_direct`, `downeyHirschfeldt_prop_9_1_7`,
  `rationalsLipschitz_leftce`).

## Main declarations

- `Papers.arxiv_2410_15563.leftCut`: the nonnegative rational left cut
  $\mathrm{LC}(\beta) = \{q \in \mathbb{Q} \mid 0 \le q < \beta\}$.
- `Papers.arxiv_2410_15563.PartrecQ`, `Papers.arxiv_2410_15563.evalOrZero`,
  `Papers.arxiv_2410_15563.IsQTranslationFun`: partial computable $\mathbb{Q}$-translation
  functions from $\mathbb{Q} \cap [0, 1)$ to $\mathbb{Q} \cap [0, 1)$ defined and strictly
  below $\alpha$ on $\mathrm{LC}(\beta)$ with left limit $\alpha$ at $\beta$.
- `Papers.arxiv_2410_15563.SolovayReducibleVia`,
  `Papers.arxiv_2410_15563.SolovayReducible`,
  `Papers.arxiv_2410_15563.TotalSolovayReducible`: Solovay reducibility ($\le_{\mathrm{S}}$)
  and total Solovay reducibility ($\le_{\mathrm{S}}^{\mathrm{tot}}$).
- `Papers.arxiv_2410_15563.MonotoneOnQ`, `Papers.arxiv_2410_15563.StrictMonoOnQ`,
  `Papers.arxiv_2410_15563.MonotoneSolovayReducible`,
  `Papers.arxiv_2410_15563.LipschitzOnQ`: monotonicity, strict monotonicity, monotone
  Solovay reducibility ($\le_{\mathrm{S}}^{\mathrm{m}}$), and Lipschitz continuity on
  rational domains.
- `Papers.arxiv_2410_15563.rationalsLipschitz_direct`,
  `Papers.arxiv_2410_15563.downeyHirschfeldt_prop_9_1_7`,
  `Papers.arxiv_2410_15563.rationalsLipschitz_leftce`,
  `Papers.arxiv_2410_15563.counterexample_rationalsLipschitz_const_prefix`: characterization of
  Solovay reducibility on arbitrary left-c.e. reals via strictly increasing Lipschitz
  $\mathbb{Q}$-translation functions, together with the constant-prefix counterexample.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`), Section 1.1 and Section 1.2 definitions
  (`TotalSolovayReducible`, `MonotoneSolovayReducible`).

## Formalization Notes

- In Section 1.1 of `arXiv:2410.15563v3` (proof of `\label{rationals-Lipschitz}`, part (b), line
  204), the base piece of the piecewise-linear $\mathbb{Q}$-translation function is written as
  $g(q) = a_0$ for $q \in [0, a_0)$ instead of $q \in [0, b_0)$, and a constant assignment
  $g(q) = a_0$ on $[0, b_0)$ when $b_0 > 0$ fails `StrictMonoOnQ`
  (`counterexample_rationalsLipschitz_const_prefix`). Prepending $0$ to both left-c.e.
  approximations makes $b_0 = 0$, eliminating the initial segment and yielding a strictly
  increasing Lipschitz $\mathbb{Q}$-translation function (`downeyHirschfeldt_prop_9_1_7`,
  `rationalsLipschitz_leftce`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open Computability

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

private lemma neBot_comap_ratCast_nhdsWithin_Iio (β : ℝ) :
    Filter.NeBot (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) := by
  rw [Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨t, ht_nhds, hts⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht_nhds
  obtain ⟨q, _, hq_hi⟩ := exists_rat_btwn (sub_lt_self β hδ)
  have hmem : (q : ℝ) ∈ Metric.ball β δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact ⟨q, hts ⟨hball hmem, hq_hi⟩⟩

/-! ### Section 1.1: Left cuts, rational translation functions, and Solovay reducibility -/

section SolovayReducibility

/-- The nonnegative rational left cut
$\mathrm{LC}(\beta) = \{q \in \mathbb{Q} \mid 0 \le q < \beta\}$. -/
def leftCut (β : ℝ) : Set ℚ := {q : ℚ | 0 ≤ q ∧ (q : ℝ) < β}

/-- Definitional equality for `leftCut`. -/
theorem leftCut_def (β : ℝ) : leftCut β = {q : ℚ | 0 ≤ q ∧ (q : ℝ) < β} := rfl

/-- Membership characterization for `leftCut`. -/
@[simp, grind =]
theorem mem_leftCut_iff {β : ℝ} {q : ℚ} : q ∈ leftCut β ↔ 0 ≤ q ∧ (q : ℝ) < β := Iff.rfl

/-- Monotonicity of `leftCut` with respect to the real threshold. -/
theorem leftCut_mono {α β : ℝ} (h : α ≤ β) : leftCut α ⊆ leftCut β :=
  fun _ hq ↦ ⟨hq.1, hq.2.trans_le h⟩

/-- Partial computability of a partial function $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$. -/
def PartrecQ (g : ℚ →. ℚ) : Prop := Partrec g

/-- Definitional equality for `PartrecQ`. -/
theorem partrecQ_def (g : ℚ →. ℚ) : PartrecQ g = Partrec g := rfl

/-- Unfolding equivalence for `PartrecQ`. -/
@[simp, grind =]
theorem partrecQ_iff {g : ℚ →. ℚ} : PartrecQ g ↔ Partrec g := Iff.rfl

/-- Totalized value of a partial rational `p : Part ℚ`, returning `0` when undefined. -/
noncomputable def evalOrZero (p : Part ℚ) : ℚ :=
  by classical exact if h : p.Dom then p.get h else 0

/-- Evaluating `evalOrZero` on a defined `Part ℚ` yields its unique value. -/
theorem evalOrZero_of_mem {p : Part ℚ} {r : ℚ} (hr : r ∈ p) : evalOrZero p = r := by
  classical
  dsimp only [evalOrZero]
  split_ifs with h
  · exact Part.get_eq_of_mem hr h
  · exact False.elim (h hr.fst)

/-- Evaluating `evalOrZero` on `Part.none` yields `0`. -/
@[simp]
theorem evalOrZero_none : evalOrZero Part.none = 0 := by
  classical
  dsimp only [evalOrZero]
  split_ifs with h
  · exact False.elim (Part.notMem_none _ (Part.get_mem h))
  · rfl

/-- A partial function $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ is a
$\mathbb{Q}$-translation function from $\beta$ to $\alpha$ if it is partially computable from
$\mathbb{Q} \cap [0, 1)$ to $\mathbb{Q} \cap [0, 1)$, defined with $g(q) < \alpha$ on
$\mathrm{LC}(\beta)$, and satisfies $\lim_{q \nearrow \beta} g(q) = \alpha$. -/
def IsQTranslationFun (g : ℚ →. ℚ) (β α : ℝ) : Prop :=
  PartrecQ g ∧
  (∀ q r : ℚ, r ∈ g q → 0 ≤ q ∧ q < 1 ∧ 0 ≤ r ∧ r < 1) ∧
  (∀ q ∈ leftCut β, ∃ r ∈ g q, (r : ℝ) < α) ∧
  Filter.Tendsto (fun q : ℚ ↦ (evalOrZero (g q) : ℝ))
    (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) (nhds α)

/-- Definitional equality for `IsQTranslationFun`. -/
theorem isQTranslationFun_def (g : ℚ →. ℚ) (β α : ℝ) : IsQTranslationFun g β α =
    (PartrecQ g ∧ (∀ q r : ℚ, r ∈ g q → 0 ≤ q ∧ q < 1 ∧ 0 ≤ r ∧ r < 1) ∧
      (∀ q ∈ leftCut β, ∃ r ∈ g q, (r : ℝ) < α) ∧
      Filter.Tendsto (fun q : ℚ ↦ (evalOrZero (g q) : ℝ))
        (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) (nhds α)) := rfl

/-- Unfolding equivalence for `IsQTranslationFun`. -/
@[simp, grind =]
theorem isQTranslationFun_iff {g : ℚ →. ℚ} {β α : ℝ} : IsQTranslationFun g β α ↔
    PartrecQ g ∧ (∀ q r : ℚ, r ∈ g q → 0 ≤ q ∧ q < 1 ∧ 0 ≤ r ∧ r < 1) ∧
    (∀ q ∈ leftCut β, ∃ r ∈ g q, (r : ℝ) < α) ∧
    Filter.Tendsto (fun q : ℚ ↦ (evalOrZero (g q) : ℝ))
      (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) (nhds α) := Iff.rfl

/-- Every value in the domain of a $\mathbb{Q}$-translation function lies in $[0, 1)$. -/
theorem IsQTranslationFun.dom_bounds {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) {q r : ℚ} (hr : r ∈ g q) : 0 ≤ q ∧ q < 1 :=
  ⟨(hg.2.1 q r hr).1, (hg.2.1 q r hr).2.1⟩

/-- Every output of a $\mathbb{Q}$-translation function lies in $[0, 1)$. -/
theorem IsQTranslationFun.range_bounds {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) {q r : ℚ} (hr : r ∈ g q) : 0 ≤ r ∧ r < 1 :=
  (hg.2.1 q r hr).2.2

/-- On `leftCut β`, a $\mathbb{Q}$-translation function from $\beta$ to $\alpha$ is defined and
takes rational values strictly below $\alpha$. -/
theorem IsQTranslationFun.exists_mem_lt {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) {q : ℚ} (hq : q ∈ leftCut β) :
    ∃ r ∈ g q, (r : ℝ) < α := hg.2.2.1 q hq

/-- Any output of a $\mathbb{Q}$-translation function from $\beta$ to $\alpha$ at $q \in
\mathrm{LC}(\beta)$ is strictly below $\alpha$. -/
theorem IsQTranslationFun.lt_of_mem {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) {q : ℚ} (hq : q ∈ leftCut β) {r : ℚ} (hr : r ∈ g q) :
    (r : ℝ) < α := by
  obtain ⟨r', hr', hlt⟩ := hg.exists_mem_lt hq; rwa [Part.mem_unique hr hr']

/-- Left-limit $\varepsilon$-$\delta$ characterization for a $\mathbb{Q}$-translation function
when $0 < \beta$. -/
theorem IsQTranslationFun.exists_delta_lt {g : ℚ →. ℚ} {β α : ℝ} (hβ : 0 < β)
    (hg : IsQTranslationFun g β α) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ β ∧
      ∀ q : ℚ, β - δ < (q : ℝ) → (q : ℝ) < β →
        ∃ r ∈ g q, (r : ℝ) < α ∧ α - (r : ℝ) < ε := by
  have ht := Metric.tendsto_nhds.mp hg.2.2.2 ε hε
  obtain ⟨t, ht_nhds, hts⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (Filter.eventually_comap.mp ht)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp ht_nhds
  refine ⟨min δ₀ β, lt_min hδ₀ hβ, min_le_right _ _, fun q hlo hhi ↦ ?_⟩
  have hq_nonneg : 0 ≤ q := Rat.cast_nonneg.mp (by linarith [min_le_right δ₀ β] : (0 : ℝ) ≤ q)
  obtain ⟨r, hr, hr_lt⟩ := hg.exists_mem_lt ⟨hq_nonneg, hhi⟩
  have hdist : (q : ℝ) ∈ Metric.ball β δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left δ₀ β], by linarith⟩
  have hval : dist ((evalOrZero (g q) : ℚ) : ℝ) α < ε := hts ⟨hball hdist, hhi⟩ q rfl
  rw [evalOrZero_of_mem hr, Real.dist_eq, abs_lt] at hval
  exact ⟨r, hr, hr_lt, by linarith [hval.1]⟩

/-- When $\beta \le 0$, any $\mathbb{Q}$-translation function from $\beta$ to $\alpha$ forces
$\alpha = 0$. -/
theorem IsQTranslationFun.eq_zero_of_nonpos {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) (hβ : β ≤ 0) : α = 0 := by
  have := neBot_comap_ratCast_nhdsWithin_Iio β
  have hzero : Filter.Tendsto (fun q : ℚ ↦ (evalOrZero (g q) : ℝ))
      (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Filter.eventually_comap.mpr ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx q rfl
    have hq_neg : q < 0 := Rat.cast_lt (K := ℝ).mp (by simpa using hx.trans_le hβ)
    have hnone : g q = Part.none :=
      Part.eq_none_iff.mpr fun r hr ↦ not_le_of_gt hq_neg (hg.dom_bounds hr).1
    simp [hnone]
  exact tendsto_nhds_unique hg.2.2.2 hzero

/-- When $0 < \beta$, any $\mathbb{Q}$-translation function from $\beta$ to $\alpha$ forces both
$\alpha \in (0, 1]$ and $\beta \in (0, 1]$. -/
theorem IsQTranslationFun.mem_Ioc_of_pos {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) (hβ : 0 < β) :
    α ∈ Set.Ioc (0 : ℝ) 1 ∧ β ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hg.exists_mem_lt ⟨le_rfl, by simpa using hβ⟩
  have hα_pos : 0 < α := (Rat.cast_nonneg.mpr (hg.range_bounds hr₀).1).trans_lt hr₀_lt
  have hβ_le_one : β ≤ 1 := by
    by_contra hgt
    obtain ⟨r₁, hr₁, _⟩ := hg.exists_mem_lt ⟨zero_le_one, by simpa using not_le.mp hgt⟩
    exact lt_irrefl (1 : ℚ) (hg.dom_bounds hr₁).2
  have := neBot_comap_ratCast_nhdsWithin_Iio β
  have hα_le_one : α ≤ 1 := by
    refine le_of_tendsto hg.2.2.2 (Filter.eventually_comap.mpr
      (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio hβ) ?_))
    rintro x ⟨hx0, hxβ⟩ q rfl
    obtain ⟨r, hr, _⟩ := hg.exists_mem_lt ⟨Rat.cast_nonneg.mp hx0.le, hxβ⟩
    rw [evalOrZero_of_mem hr]
    exact_mod_cast (hg.range_bounds hr).2.le
  exact ⟨⟨hα_pos, hα_le_one⟩, ⟨hβ, hβ_le_one⟩⟩

/-- A $\mathbb{Q}$-translation function $g$ witnesses Solovay reducibility
$\alpha \le_{\mathrm{S}} \beta$ if there is a real constant $c$ with
$\alpha - g(q) < c(\beta - q)$ for all $q \in \mathrm{LC}(\beta)$. -/
def SolovayReducibleVia (g : ℚ →. ℚ) (α β : ℝ) : Prop :=
  IsQTranslationFun g β α ∧
    ∃ c : ℝ, ∀ q ∈ leftCut β, ∀ r ∈ g q, α - (r : ℝ) < c * (β - (q : ℝ))

/-- Definitional equality for `SolovayReducibleVia`. -/
theorem solovayReducibleVia_def (g : ℚ →. ℚ) (α β : ℝ) : SolovayReducibleVia g α β =
    (IsQTranslationFun g β α ∧
      ∃ c : ℝ, ∀ q ∈ leftCut β, ∀ r ∈ g q, α - (r : ℝ) < c * (β - (q : ℝ))) := rfl

/-- Unfolding equivalence for `SolovayReducibleVia`. -/
@[simp, grind =]
theorem solovayReducibleVia_iff {g : ℚ →. ℚ} {α β : ℝ} : SolovayReducibleVia g α β ↔
    IsQTranslationFun g β α ∧
      ∃ c : ℝ, ∀ q ∈ leftCut β, ∀ r ∈ g q, α - (r : ℝ) < c * (β - (q : ℝ)) := Iff.rfl

/-- Solovay reducibility $\alpha \le_{\mathrm{S}} \beta$ via a $\mathbb{Q}$-translation
function. -/
def SolovayReducible (α β : ℝ) : Prop := ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β

/-- Definitional equality for `SolovayReducible`. -/
theorem solovayReducible_def (α β : ℝ) :
    SolovayReducible α β = ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β := rfl

/-- Unfolding equivalence for `SolovayReducible`. -/
@[simp, grind =]
theorem solovayReducible_iff {α β : ℝ} :
    SolovayReducible α β ↔ ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β := Iff.rfl

/-- Extracting `SolovayReducible` from a witness `SolovayReducibleVia`. -/
theorem SolovayReducibleVia.solovayReducible {g : ℚ →. ℚ} {α β : ℝ}
    (h : SolovayReducibleVia g α β) : SolovayReducible α β := ⟨g, h⟩

/-- Total Solovay reducibility $\alpha \le_{\mathrm{S}}^{\mathrm{tot}} \beta$: Solovay
reducibility via a $\mathbb{Q}$-translation function defined on all of
$\mathbb{Q} \cap [0, 1)$. -/
def TotalSolovayReducible (α β : ℝ) : Prop :=
  ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ ∀ q : ℚ, 0 ≤ q → q < 1 → (g q).Dom

/-- Definitional equality for `TotalSolovayReducible`. -/
theorem totalSolovayReducible_def (α β : ℝ) : TotalSolovayReducible α β =
    (∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ ∀ q : ℚ, 0 ≤ q → q < 1 → (g q).Dom) := rfl

/-- Unfolding equivalence for `TotalSolovayReducible`. -/
@[simp, grind =]
theorem totalSolovayReducible_iff {α β : ℝ} : TotalSolovayReducible α β ↔
    ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ ∀ q : ℚ, 0 ≤ q → q < 1 → (g q).Dom := Iff.rfl

/-- Total Solovay reducibility implies Solovay reducibility. -/
theorem TotalSolovayReducible.solovayReducible {α β : ℝ}
    (h : TotalSolovayReducible α β) : SolovayReducible α β :=
  let ⟨g, hg, _⟩ := h; ⟨g, hg⟩

/-- Nondecreasing monotonicity on the domain of a partial rational function. -/
def MonotoneOnQ (g : ℚ →. ℚ) : Prop :=
  ∀ ⦃p q : ℚ⦄, p ≤ q → ∀ rp ∈ g p, ∀ rq ∈ g q, rp ≤ rq

/-- Definitional equality for `MonotoneOnQ`. -/
theorem monotoneOnQ_def (g : ℚ →. ℚ) :
    MonotoneOnQ g = ∀ ⦃p q : ℚ⦄, p ≤ q → ∀ rp ∈ g p, ∀ rq ∈ g q, rp ≤ rq := rfl

/-- Unfolding equivalence for `MonotoneOnQ`. -/
@[simp, grind =]
theorem monotoneOnQ_iff {g : ℚ →. ℚ} :
    MonotoneOnQ g ↔ ∀ ⦃p q : ℚ⦄, p ≤ q → ∀ rp ∈ g p, ∀ rq ∈ g q, rp ≤ rq := Iff.rfl

/-- Strict monotonicity on the domain of a partial rational function. -/
def StrictMonoOnQ (g : ℚ →. ℚ) : Prop :=
  ∀ ⦃p q : ℚ⦄, p < q → ∀ rp ∈ g p, ∀ rq ∈ g q, rp < rq

/-- Definitional equality for `StrictMonoOnQ`. -/
theorem strictMonoOnQ_def (g : ℚ →. ℚ) :
    StrictMonoOnQ g = ∀ ⦃p q : ℚ⦄, p < q → ∀ rp ∈ g p, ∀ rq ∈ g q, rp < rq := rfl

/-- Unfolding equivalence for `StrictMonoOnQ`. -/
@[simp, grind =]
theorem strictMonoOnQ_iff {g : ℚ →. ℚ} :
    StrictMonoOnQ g ↔ ∀ ⦃p q : ℚ⦄, p < q → ∀ rp ∈ g p, ∀ rq ∈ g q, rp < rq := Iff.rfl

/-- Strict monotonicity on rational domains implies nondecreasing monotonicity. -/
theorem StrictMonoOnQ.monotoneOnQ {g : ℚ →. ℚ} (hg : StrictMonoOnQ g) : MonotoneOnQ g := by
  intro p q hpq rp hrp rq hrq
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [Part.mem_unique hrp hrq]
  · exact (hg hlt rp hrp rq hrq).le

/-- Monotone Solovay reducibility $\alpha \le_{\mathrm{S}}^{\mathrm{m}} \beta$ via a
nondecreasing $\mathbb{Q}$-translation function. -/
def MonotoneSolovayReducible (α β : ℝ) : Prop :=
  ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ MonotoneOnQ g

/-- Definitional equality for `MonotoneSolovayReducible`. -/
theorem monotoneSolovayReducible_def (α β : ℝ) : MonotoneSolovayReducible α β =
    (∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ MonotoneOnQ g) := rfl

/-- Unfolding equivalence for `MonotoneSolovayReducible`. -/
@[simp, grind =]
theorem monotoneSolovayReducible_iff {α β : ℝ} : MonotoneSolovayReducible α β ↔
    ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ MonotoneOnQ g := Iff.rfl

/-- Monotone Solovay reducibility implies Solovay reducibility. -/
theorem MonotoneSolovayReducible.solovayReducible {α β : ℝ}
    (h : MonotoneSolovayReducible α β) : SolovayReducible α β :=
  let ⟨g, hg, _⟩ := h; ⟨g, hg⟩

/-- Lipschitz continuity of $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ on
$I \subseteq \mathbb{R}$ with strict constant $d > 0$. -/
def LipschitzOnQ (g : ℚ →. ℚ) (I : Set ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ ⦃p q : ℚ⦄, p ≠ q → (p : ℝ) ∈ I → (q : ℝ) ∈ I →
    ∀ rp ∈ g p, ∀ rq ∈ g q, |(rq : ℝ) - (rp : ℝ)| < d * |(q : ℝ) - (p : ℝ)|

/-- Definitional equality for `LipschitzOnQ`. -/
theorem lipschitzOnQ_def (g : ℚ →. ℚ) (I : Set ℝ) : LipschitzOnQ g I =
    (∃ d : ℝ, 0 < d ∧ ∀ ⦃p q : ℚ⦄, p ≠ q → (p : ℝ) ∈ I → (q : ℝ) ∈ I →
      ∀ rp ∈ g p, ∀ rq ∈ g q, |(rq : ℝ) - (rp : ℝ)| < d * |(q : ℝ) - (p : ℝ)|) := rfl

/-- Unfolding equivalence for `LipschitzOnQ`. -/
@[simp, grind =]
theorem lipschitzOnQ_iff {g : ℚ →. ℚ} {I : Set ℝ} : LipschitzOnQ g I ↔
    ∃ d : ℝ, 0 < d ∧ ∀ ⦃p q : ℚ⦄, p ≠ q → (p : ℝ) ∈ I → (q : ℝ) ∈ I →
      ∀ rp ∈ g p, ∀ rq ∈ g q, |(rq : ℝ) - (rp : ℝ)| < d * |(q : ℝ) - (p : ℝ)| := Iff.rfl

/-- Non-strict Lipschitz characterization for `LipschitzOnQ`. -/
theorem lipschitzOnQ_iff_le {g : ℚ →. ℚ} {I : Set ℝ} : LipschitzOnQ g I ↔
    ∃ d : ℝ, 0 ≤ d ∧ ∀ ⦃p q : ℚ⦄, (p : ℝ) ∈ I → (q : ℝ) ∈ I →
      ∀ rp ∈ g p, ∀ rq ∈ g q, |(rq : ℝ) - (rp : ℝ)| ≤ d * |(q : ℝ) - (p : ℝ)| := by
  refine ⟨fun ⟨d, hd, h⟩ ↦ ⟨d, hd.le, fun p q hp hq rp hrp rq hrq ↦ ?_⟩,
    fun ⟨d, _, h⟩ ↦ ⟨d + 1, by linarith, fun p q hpq hp hq rp hrp rq hrq ↦ ?_⟩⟩
  · rcases eq_or_ne p q with rfl | hpq
    · rw [Part.mem_unique hrp hrq]; simp
    · exact (h hpq hp hq rp hrp rq hrq).le
  · exact (h hp hq rp hrp rq hrq).trans_lt (mul_lt_mul_of_pos_right (lt_add_one d)
      (abs_pos.mpr (sub_ne_zero.mpr (Rat.cast_injective.ne hpq.symm))))

/-! ### Lipschitz characterization of Solovay reducibility -/

/-- Any Lipschitz continuous $\mathbb{Q}$-translation function on $[0, \beta)$
witnesses Solovay reducibility $\alpha \le_{\mathrm{S}} \beta$. -/
theorem rationalsLipschitz_direct {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) (hlip : LipschitzOnQ g (Set.Ico 0 β)) :
    SolovayReducibleVia g α β := by
  obtain ⟨d, _, hlip_bound⟩ := hlip
  refine ⟨hg, d + 1, fun q hq rq hrq ↦ ?_⟩
  have hq_mem : (q : ℝ) ∈ Set.Ico 0 β := ⟨Rat.cast_nonneg.mpr hq.1, hq.2⟩
  have hle : α - (rq : ℝ) ≤ d * (β - (q : ℝ)) := by
    have hcast_tend : Filter.Tendsto (Rat.cast : ℚ → ℝ)
        (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) (𝓝 β) := by
      simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap
    have hev : ∀ᶠ p : ℚ in Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β)),
        (evalOrZero (g p) : ℝ) - (rq : ℝ) ≤ d * ((p : ℝ) - (q : ℝ)) := by
      refine Filter.eventually_comap.mpr (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio hq.2) ?_)
      rintro x ⟨hqp, hxβ⟩ p rfl
      have hp_cut : p ∈ leftCut β := ⟨Rat.cast_nonneg.mp (hq_mem.1.trans hqp.le), hxβ⟩
      obtain ⟨rp, hrp, _⟩ := hg.exists_mem_lt hp_cut
      rw [evalOrZero_of_mem hrp]
      have hp_ne : p ≠ q := Rat.cast_injective.ne (ne_of_gt (Rat.cast_lt.mp hqp))
      have hbd := hlip_bound hp_ne.symm hq_mem ⟨Rat.cast_nonneg.mpr hp_cut.1, hxβ⟩ rq hrq rp hrp
      rw [abs_of_pos (sub_pos.mpr hqp)] at hbd
      exact (le_abs_self _).trans hbd.le
    have : Filter.NeBot (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))) :=
      neBot_comap_ratCast_nhdsWithin_Iio β
    exact le_of_tendsto_of_tendsto (hg.2.2.2.sub tendsto_const_nhds)
      (tendsto_const_nhds.mul (hcast_tend.sub tendsto_const_nhds)) hev
  exact hle.trans_lt (mul_lt_mul_of_pos_right (lt_add_one d) (sub_pos.mpr hq.2))

/-- Corollary form of `rationalsLipschitz_direct` concluding `SolovayReducible α β`. -/
theorem rationalsLipschitz_direct_solovay {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsQTranslationFun g β α) (hlip : LipschitzOnQ g (Set.Ico 0 β)) :
    SolovayReducible α β :=
  (rationalsLipschitz_direct hg hlip).solovayReducible

private def optAnyLt (o : Option ℚ) (u : ℚ) : Bool :=
  Option.casesOn o false fun r ↦ decide (r < u)

private lemma computable_optAnyLt : Computable₂ optAnyLt :=
  Computable₂.mk <| Computable.option_casesOn Computable.fst (Computable.const false)
    (computable_ratLt_bool.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂

/-- Synchronized strictly increasing left-c.e. approximations for $\alpha \le_{\mathrm{S}} \beta$
starting at $0$ with bounded step ratios $a_{n+1} - a_n < d(b_{n+1} - b_n)$. -/
theorem downeyHirschfeldt_prop_9_1_7 {α β : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hlα : IsLeftComputableReal α) (hlβ : IsLeftComputableReal β)
    (hS : SolovayReducible α β) :
    ∃ d : ℚ, 0 < d ∧ ∃ a b : ℕ → ℚ,
      a 0 = 0 ∧ b 0 = 0 ∧ Computable a ∧ Computable b ∧ StrictMono a ∧ StrictMono b ∧
      Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) ∧
      Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) ∧
      ∀ n : ℕ, a (n + 1) - a n < d * (b (n + 1) - b n) := by
  obtain ⟨g, hg, c, hsol⟩ := hS
  obtain ⟨r₀, hr₀, _⟩ := hg.exists_mem_lt ⟨le_rfl, by simpa using hβ.1⟩
  have hsol₀ := hsol 0 ⟨le_rfl, by simpa using hβ.1⟩ r₀ hr₀
  rw [Rat.cast_zero, sub_zero] at hsol₀
  have hc_pos : 0 < c := by nlinarith [hβ.1]
  obtain ⟨d₀, hcd₀, _⟩ := exists_rat_btwn (lt_add_one c)
  have hd₀_rat : 0 < d₀ := Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_zero]; linarith)
  obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlα
  obtain ⟨bRaw, hbRaw_comp, hbRaw_strict, hbRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlβ
  obtain ⟨a₁, ha₁_pos0, ha₁_comp, ha₁_strict, ha₁_tend⟩ :=
    strictMono_shift_pos hα.1 haRaw_comp haRaw_strict haRaw_tend
  obtain ⟨b₁, hb₁_pos0, hb₁_comp, hb₁_strict, hb₁_tend⟩ :=
    strictMono_shift_pos hβ.1 hbRaw_comp hbRaw_strict hbRaw_tend
  have hb₁_cut : ∀ m : ℕ, b₁ m ∈ leftCut β := fun m ↦
    ⟨hb₁_pos0.le.trans (hb₁_strict.monotone (Nat.zero_le m)),
      ratCast_strictMono_lt hb₁_strict hb₁_tend m⟩
  obtain ⟨step, hstep_comp, hstep_sound, hstep_compl⟩ := exists_computable_stage_of_partrec hg.1
  obtain ⟨rInit, hrInit, hrInit_lt⟩ := hg.exists_mem_lt (hb₁_cut 0)
  obtain ⟨k₀, hk₀⟩ := (ha₁_tend.eventually (lt_mem_nhds hrInit_lt)).exists
  let decodeTriple : ℕ → (ℕ × ℕ) × ℕ := Denumerable.ofNat ((ℕ × ℕ) × ℕ)
  let goodStep : ℕ → ℕ × ℕ → ℕ → Bool := fun _ km code ↦
    let p := decodeTriple code
    decide (km.1 < p.1.1) && decide (km.2 < p.1.2) &&
      decide (a₁ p.1.1 - a₁ km.1 < d₀ * (b₁ p.1.2 - b₁ km.2)) &&
      optAnyLt (step p.2 (b₁ p.1.2)) (a₁ p.1.1)
  have hgood_comp : Computable fun p : (ℕ × (ℕ × ℕ)) × ℕ ↦ goodStep p.1.1 p.1.2 p.2 := by
    have hp : Computable fun p : (ℕ × (ℕ × ℕ)) × ℕ ↦ decodeTriple p.2 :=
      (Computable.ofNat ((ℕ × ℕ) × ℕ)).comp Computable.snd
    have hkm : Computable fun p : (ℕ × (ℕ × ℕ)) × ℕ ↦ p.1.2 := Computable.snd.comp Computable.fst
    have hk' := Computable.fst.comp (Computable.fst.comp hp)
    have hm' := Computable.snd.comp (Computable.fst.comp hp)
    exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp hkm) hk')
        (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp hkm) hm'))
      (computable_ratLt_bool.comp
        (computable_rat_sub.comp (ha₁_comp.comp hk') (ha₁_comp.comp (Computable.fst.comp hkm)))
        (computable_rat_mul.comp (Computable.const d₀) (computable_rat_sub.comp
          (hb₁_comp.comp hm') (hb₁_comp.comp (Computable.snd.comp hkm))))))
      (computable_optAnyLt.comp (hstep_comp.comp (Computable.snd.comp hp) (hb₁_comp.comp hm'))
        (ha₁_comp.comp hk'))
  let Inv : ℕ × ℕ → Prop := fun km ↦ ∃ r ∈ g (b₁ km.2), r < a₁ km.1
  have hex_step : ∀ (_ : ℕ) (km : ℕ × ℕ), Inv km → ∃ code : ℕ, goodStep 0 km code = true := by
    rintro _ ⟨k, m⟩ ⟨r, hr, hr_lt⟩
    have hgap : α - (a₁ k : ℝ) < (d₀ : ℝ) * (β - (b₁ m : ℝ)) := by
      linarith [Rat.cast_lt (K := ℝ).mpr hr_lt, hsol (b₁ m) (hb₁_cut m) r hr,
        mul_lt_mul_of_pos_right hcd₀ (sub_pos.mpr (ratCast_strictMono_lt hb₁_strict hb₁_tend m))]
    have htend_rhs : Filter.Tendsto (fun m' : ℕ ↦ (d₀ : ℝ) * ((b₁ m' : ℝ) - (b₁ m : ℝ)))
        Filter.atTop (𝓝 ((d₀ : ℝ) * (β - (b₁ m : ℝ)))) :=
      tendsto_const_nhds.mul (hb₁_tend.sub tendsto_const_nhds)
    obtain ⟨m', hm'_gt, _⟩ :=
      ((Filter.eventually_gt_atTop m).and (htend_rhs.eventually (lt_mem_nhds hgap))).exists
    obtain ⟨r', hr', hr'_lt⟩ := hg.exists_mem_lt (hb₁_cut m')
    obtain ⟨s, hs⟩ := hstep_compl (b₁ m') r' hr'
    obtain ⟨k', hk'_gt, hk'_max⟩ := ((Filter.eventually_gt_atTop k).and (ha₁_tend.eventually
      (lt_mem_nhds (max_lt (ratCast_strictMono_lt ha₁_strict ha₁_tend k) hr'_lt)))).exists
    have hr'_lt_k' : r' < a₁ k' :=
      Rat.cast_lt.mp ((le_max_right (a₁ k : ℝ) (r' : ℝ)).trans_lt hk'_max)
    have hrat_gap : a₁ k' - a₁ k < d₀ * (b₁ m' - b₁ m) := by
      rw [← Rat.cast_lt (K := ℝ)]; push_cast
      linarith [ratCast_strictMono_lt ha₁_strict ha₁_tend k']
    refine ⟨@Encodable.encode ((ℕ × ℕ) × ℕ) Primcodable.toEncodable ((k', m'), s), ?_⟩
    have hdec : decodeTriple
        (@Encodable.encode ((ℕ × ℕ) × ℕ) Primcodable.toEncodable ((k', m'), s)) = ((k', m'), s) :=
      Denumerable.ofNat_encode _
    simp only [goodStep, hdec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk'_gt, hm'_gt⟩, hrat_gap⟩, by simp [optAnyLt, Option.mem_def.mp hs, hr'_lt_k']⟩
  have hstep_comp_km : Computable fun p : (ℕ × (ℕ × ℕ)) × ℕ ↦ (decodeTriple p.2).1 :=
    Computable.fst.comp ((Computable.ofNat ((ℕ × ℕ) × ℕ)).comp Computable.snd)
  have hinv_step : ∀ (_ : ℕ) km code, Inv km → goodStep 0 km code = true →
      Inv (decodeTriple code).1 := by
    intro _ km code _ hgood
    simp only [goodStep, Bool.and_eq_true, decide_eq_true_eq] at hgood
    cases hs_eq : step (decodeTriple code).2 (b₁ (decodeTriple code).1.2) with
    | none => simp [optAnyLt, hs_eq] at hgood
    | some r' =>
      simp only [optAnyLt, hs_eq, decide_eq_true_eq] at hgood
      exact ⟨r', hstep_sound _ _ _ hs_eq, hgood.2⟩
  obtain ⟨kmSeq, _, hkmSeq_comp, hkmSeq_prop⟩ :=
    computable_rfind_iter (k₀, 0) goodStep (fun _ _ code ↦ (decodeTriple code).1)
      hgood_comp hstep_comp_km Inv ⟨rInit, hrInit, Rat.cast_lt.mp hk₀⟩ hex_step hinv_step
  have hkmSeq_step : ∀ n : ℕ,
      (kmSeq n).1 < (kmSeq (n + 1)).1 ∧ (kmSeq n).2 < (kmSeq (n + 1)).2 ∧
      a₁ (kmSeq (n + 1)).1 - a₁ (kmSeq n).1 < d₀ * (b₁ (kmSeq (n + 1)).2 - b₁ (kmSeq n).2) := by
    intro n; obtain ⟨code, hgood, hnext_eq⟩ := (hkmSeq_prop n).2
    simp only [goodStep, Bool.and_eq_true, decide_eq_true_eq] at hgood
    rw [hnext_eq]; exact ⟨hgood.1.1.1, hgood.1.1.2, hgood.1.2⟩
  have hkmSeq_ge : ∀ n : ℕ, n ≤ (kmSeq n).1 ∧ n ≤ (kmSeq n).2 := fun n ↦ by
    induction n with
    | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ n ih =>
      have h1 := ih.1; have h2 := ih.2
      have s1 := (hkmSeq_step n).1; have s2 := (hkmSeq_step n).2.1
      exact ⟨by omega, by omega⟩
  have hb₂_pos0 : 0 < b₁ (kmSeq 0).2 := hb₁_pos0.trans_le (hb₁_strict.monotone (Nat.zero_le _))
  obtain ⟨a, ha0, ha_succ, ha_comp, ha_strict, ha_tend, _⟩ :=
    strictMono_prepend_zero (f := fun n ↦ a₁ (kmSeq n).1)
      (ha₁_pos0.trans_le (ha₁_strict.monotone (Nat.zero_le _)))
      (ha₁_comp.comp (Computable.fst.comp hkmSeq_comp))
      (strictMono_nat_of_lt_succ fun n ↦ ha₁_strict (hkmSeq_step n).1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le ha₁_tend tendsto_const_nhds
        (fun n ↦ Rat.cast_le.mpr (ha₁_strict.monotone (hkmSeq_ge n).1))
        (fun n ↦ (ratCast_strictMono_lt ha₁_strict ha₁_tend (kmSeq n).1).le))
  obtain ⟨b, hb0, hb_succ, hb_comp, hb_strict, hb_tend, _⟩ :=
    strictMono_prepend_zero (f := fun n ↦ b₁ (kmSeq n).2) hb₂_pos0
      (hb₁_comp.comp (Computable.snd.comp hkmSeq_comp))
      (strictMono_nat_of_lt_succ fun n ↦ hb₁_strict (hkmSeq_step n).2.1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hb₁_tend tendsto_const_nhds
        (fun n ↦ Rat.cast_le.mpr (hb₁_strict.monotone (hkmSeq_ge n).2))
        (fun n ↦ (ratCast_strictMono_lt hb₁_strict hb₁_tend (kmSeq n).2).le))
  let d : ℚ := Max.max d₀ (a₁ (kmSeq 0).1 / b₁ (kmSeq 0).2 + 1)
  refine ⟨d, lt_of_lt_of_le hd₀_rat (le_max_left _ _), a, b, ha0, hb0, ha_comp, hb_comp,
    ha_strict, hb_strict, ha_tend, hb_tend, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [ha0, hb0, ha_succ 0, hb_succ 0]
    have hdiv : a₁ (kmSeq 0).1 - 0 <
        (a₁ (kmSeq 0).1 / b₁ (kmSeq 0).2 + 1) * (b₁ (kmSeq 0).2 - 0) := by
      rw [sub_zero, sub_zero, add_mul, div_mul_cancel₀ _ (ne_of_gt hb₂_pos0), one_mul]; linarith
    exact hdiv.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  | succ m =>
    rw [ha_succ m, ha_succ (m + 1), hb_succ m, hb_succ (m + 1)]
    exact (hkmSeq_step m).2.2.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.mpr (hb₁_strict (hkmSeq_step m).2.1).le))

private lemma rationalsLipschitz_leftce_of_Ioc {α β : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hlα : IsLeftComputableReal α) (hlβ : IsLeftComputableReal β)
    (hS : SolovayReducible α β) :
    ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ LipschitzOnQ g (Set.Ico 0 β) ∧ StrictMonoOnQ g := by
  obtain ⟨d, hd_pos, a, b, ha0, hb0, ha_comp, hb_comp, ha_strict, hb_strict,
    ha_tend, hb_tend, hratio⟩ := downeyHirschfeldt_prop_9_1_7 hα hβ hlα hlβ hS
  have ha_lt : ∀ n : ℕ, (a n : ℝ) < α := ratCast_strictMono_lt ha_strict ha_tend
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := ratCast_strictMono_lt hb_strict hb_tend
  let segIdx : ℚ →. ℕ := fun q ↦ Nat.rfind fun n : ℕ ↦ Part.some (decide (q < b (n + 1)))
  let segVal : ℚ → ℕ → ℚ := fun q n ↦
    a n + ((a (n + 1) - a n) / (b (n + 1) - b n)) * (q - b n)
  let gRaw : ℚ →. ℚ := fun q ↦ (segIdx q).map (segVal q)
  have hsegIdx_comp : Partrec segIdx :=
    Partrec.rfind (computable_ratLt_bool.comp Computable.fst
      (hb_comp.comp (Computable.succ.comp Computable.snd))).partrec
  have hsegVal_comp : Computable₂ segVal :=
    Computable₂.mk <| computable_rat_add.comp (ha_comp.comp Computable.snd)
      (computable_rat_mul.comp
        ((computable_rat_div.comp
          (computable_rat_sub.comp (ha_comp.comp Computable.succ) ha_comp)
          (computable_rat_sub.comp (hb_comp.comp Computable.succ) hb_comp)).comp Computable.snd)
        (computable_rat_sub.comp Computable.fst (hb_comp.comp Computable.snd)))
  have hg_part : Partrec (restrictUnitQ gRaw) :=
    partrec_restrictUnitQ (hsegIdx_comp.map hsegVal_comp)
  have hmem_segIdx : ∀ {q : ℚ} (_hq0 : 0 ≤ q) {n : ℕ},
      n ∈ segIdx q ↔ b n ≤ q ∧ q < b (n + 1) := by
    intro q hq0 n; dsimp only [segIdx]; rw [mem_rfind_bool_iff]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    refine ⟨fun ⟨hlt, hmin⟩ ↦ ⟨?_, hlt⟩, fun ⟨hle, hlt⟩ ↦ ⟨hlt, fun m hm ↦ ?_⟩⟩
    · cases n with
      | zero => exact hb0 ▸ hq0
      | succ m => exact hmin m (Nat.lt_succ_self m)
    · exact (hb_strict.monotone (Nat.succ_le_of_lt hm)).trans hle
  have hmem_g : ∀ {q r : ℚ}, r ∈ restrictUnitQ gRaw q ↔
      0 ≤ q ∧ q < 1 ∧ ∃ n : ℕ, b n ≤ q ∧ q < b (n + 1) ∧ r = segVal q n := by
    intro q r; rw [mem_restrictUnitQ_iff]; dsimp only [gRaw]; rw [Part.mem_map_iff]
    exact ⟨fun ⟨⟨hq0, hq1⟩, n, hn, hEq⟩ ↦
        ⟨hq0, hq1, n, ((hmem_segIdx hq0).mp hn).1, ((hmem_segIdx hq0).mp hn).2, hEq.symm⟩,
      fun ⟨hq0, hq1, n, hlo, hhi, hEq⟩ ↦
        ⟨⟨hq0, hq1⟩, n, (hmem_segIdx hq0).mpr ⟨hlo, hhi⟩, hEq.symm⟩⟩
  have hseg_bounds : ∀ {q : ℚ} {n : ℕ}, b n ≤ q → q < b (n + 1) →
      a n ≤ segVal q n ∧ segVal q n < a (n + 1) := by
    intro q n hlo hhi
    have hb_diff : 0 < b (n + 1) - b n := sub_pos.mpr (hb_strict (Nat.lt_succ_self n))
    have hslope_pos : 0 < (a (n + 1) - a n) / (b (n + 1) - b n) :=
      div_pos (sub_pos.mpr (ha_strict (Nat.lt_succ_self n))) hb_diff
    dsimp only [segVal]
    refine ⟨le_add_of_nonneg_right (mul_nonneg hslope_pos.le (sub_nonneg.mpr hlo)), ?_⟩
    have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hhi (b n)) hslope_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hb_diff)] at hmul; linarith
  have hseg_diff : ∀ (n : ℕ) (u v : ℚ),
      segVal v n - segVal u n = ((a (n + 1) - a n) / (b (n + 1) - b n)) * (v - u) := by
    intro n u v; dsimp only [segVal]; ring
  have hslope_lt : ∀ n : ℕ, (a (n + 1) - a n) / (b (n + 1) - b n) < d := fun n ↦
    (div_lt_iff₀ (sub_pos.mpr (hb_strict (Nat.lt_succ_self n)))).mpr (hratio n)
  have hseg_knot : ∀ k : ℕ, segVal (b (k + 1)) k = a (k + 1) := fun k ↦ by
    dsimp only [segVal]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (hb_strict (Nat.lt_succ_self k)))),
      add_sub_cancel]
  have hmulti_lt : ∀ t m : ℕ, ∀ p q : ℚ,
      p < b (m + 1) → b (m + t) ≤ q → p < q → segVal q (m + t) - segVal p m < d * (q - p) := by
    intro t; induction t with
    | zero =>
      intro m p q _ _ hpq; simp only [add_zero, hseg_diff]
      exact mul_lt_mul_of_pos_right (hslope_lt m) (sub_pos.mpr hpq)
    | succ k ih =>
      intro m p q hpm1 hqm _
      have h1 : a (m + k + 1) - segVal p m < d * (b (m + k + 1) - p) := by
        rw [← hseg_knot (m + k)]; exact ih m p (b (m + k + 1)) hpm1
          (hb_strict.monotone (by omega)) (hpm1.trans_le (hb_strict.monotone (by omega)))
      have h2 : segVal q (m + k + 1) - a (m + k + 1) ≤ d * (q - b (m + k + 1)) := by
        have hknot : segVal (b (m + k + 1)) (m + k + 1) = a (m + k + 1) := by simp [segVal]
        rw [← hknot, hseg_diff]
        exact mul_le_mul_of_nonneg_right (hslope_lt _).le (sub_nonneg.mpr hqm)
      rw [← add_assoc]; linarith
  have hpair_lt : ∀ {p q : ℚ} {m n : ℕ}, p < q →
      b m ≤ p → p < b (m + 1) → b n ≤ q → q < b (n + 1) →
      segVal p m < segVal q n ∧ segVal q n - segVal p m < d * (q - p) := by
    intro p q m n hpq hpm hpm1 hqn hqn1
    have hmn : m ≤ n := by by_contra hnm; linarith [hb_strict.monotone (show n + 1 ≤ m by omega)]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine ⟨?_, hmulti_lt t m p q hpm1 hqn hpq⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [add_zero] at hqn hqn1 ⊢
      have hslope_pos : 0 < (a (m + 1) - a m) / (b (m + 1) - b m) :=
        div_pos (sub_pos.mpr (ha_strict (Nat.lt_succ_self m)))
          (sub_pos.mpr (hb_strict (Nat.lt_succ_self m)))
      dsimp only [segVal]; nlinarith
    · exact (hseg_bounds hpm hpm1).2.trans_le
        ((ha_strict.monotone (by omega)).trans (hseg_bounds hqn hqn1).1)
  have hstrict_g : StrictMonoOnQ (restrictUnitQ gRaw) := by
    intro p q hpq rp hrp rq hrq; rw [hmem_g] at hrp hrq
    obtain ⟨_, _, m, hpm, hpm1, rfl⟩ := hrp; obtain ⟨_, _, n, hqn, hqn1, rfl⟩ := hrq
    exact (hpair_lt hpq hpm hpm1 hqn hqn1).1
  have hq_seg : ∀ {q : ℚ}, q ∈ leftCut β → ∃ n : ℕ, b n ≤ q ∧ q < b (n + 1) := by
    intro q hq; obtain ⟨N, hN⟩ := (hb_tend.eventually (lt_mem_nhds hq.2)).exists
    have hN_rat : q < b N := Rat.cast_lt.mp hN
    have hN_pos : 0 < N := by
      by_contra h0; have hN0 : N = 0 := by omega
      rw [hN0, hb0] at hN_rat; exact (not_lt_of_ge hq.1) hN_rat
    obtain ⟨n, hn_mem⟩ := exists_mem_rfind_bool (p := fun k : ℕ ↦ decide (q < b (k + 1)))
      ⟨N - 1, by simp [Nat.sub_add_cancel hN_pos, hN_rat]⟩
    exact ⟨n, (hmem_segIdx hq.1).mp hn_mem⟩
  have hg_trans : IsQTranslationFun (restrictUnitQ gRaw) β α := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro q r hr; rw [hmem_g] at hr; obtain ⟨hq0, hq1, n, hlo, hhi, rfl⟩ := hr
      have hbd := hseg_bounds hlo hhi
      exact ⟨hq0, hq1, (ha0 ▸ ha_strict.monotone (Nat.zero_le n)).trans hbd.1,
        hbd.2.trans (Rat.cast_lt.mp (by simpa using (ha_lt (n + 1)).trans_le hα.2))⟩
    · intro q hq
      have hq_lt_one : q < 1 := Rat.cast_lt.mp (by simpa using hq.2.trans_le hβ.2)
      obtain ⟨n, hlo, hhi⟩ := hq_seg hq
      exact ⟨segVal q n, hmem_g.mpr ⟨hq.1, hq_lt_one, n, hlo, hhi, rfl⟩,
        (Rat.cast_lt.mpr (hseg_bounds hlo hhi).2).trans (ha_lt (n + 1))⟩
    · rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := (ha_tend.eventually (lt_mem_nhds (sub_lt_self α hε))).exists
      refine Filter.eventually_comap.mpr
        (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio (hb_lt N)) ?_)
      rintro x ⟨hlo, hhi⟩ q rfl
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((Rat.cast_nonneg.mpr (hb0 ▸ hb_strict.monotone
        (Nat.zero_le N))).trans hlo.le)
      have hq1 : q < 1 := Rat.cast_lt.mp (by simpa using hhi.trans_le hβ.2)
      obtain ⟨n, hlo_n, hhi_n⟩ := hq_seg ⟨hq0, hhi⟩
      rw [evalOrZero_of_mem (hmem_g.mpr ⟨hq0, hq1, n, hlo_n, hhi_n, rfl⟩), Real.dist_eq, abs_lt]
      have hNn : N ≤ n := by
        by_contra hnN; have hq_gt : b N < q := Rat.cast_lt.mp hlo
        linarith [hb_strict.monotone (show n + 1 ≤ N by omega)]
      have hbd := hseg_bounds hlo_n hhi_n
      exact ⟨by linarith [hN.trans_le (Rat.cast_le.mpr ((ha_strict.monotone hNn).trans hbd.1))],
        by linarith [(Rat.cast_lt.mpr hbd.2).trans (ha_lt (n + 1))]⟩
  have hlip_of_lt : ∀ {p q : ℚ}, p < q →
      ∀ rp ∈ restrictUnitQ gRaw p, ∀ rq ∈ restrictUnitQ gRaw q,
        |(rq : ℝ) - (rp : ℝ)| < (d : ℝ) * |(q : ℝ) - (p : ℝ)| := by
    intro p q hp_lt rp hrp rq hrq; rw [hmem_g] at hrp hrq
    obtain ⟨_, _, m, hpm, hpm1, rfl⟩ := hrp; obtain ⟨_, _, n, hqn, hqn1, rfl⟩ := hrq
    obtain ⟨hval_lt, hdiff_lt⟩ := hpair_lt hp_lt hpm hpm1 hqn hqn1
    rw [abs_of_pos (sub_pos.mpr (Rat.cast_lt.mpr hval_lt)),
      abs_of_pos (sub_pos.mpr (Rat.cast_lt.mpr hp_lt))]
    exact_mod_cast hdiff_lt
  have hlip_g : LipschitzOnQ (restrictUnitQ gRaw) (Set.Ico 0 β) := by
    refine ⟨d, Rat.cast_pos.mpr hd_pos, fun p q hpq _ _ rp hrp rq hrq ↦ ?_⟩
    rcases lt_trichotomy p q with hp_lt | rfl | hq_lt
    · exact hlip_of_lt hp_lt rp hrp rq hrq
    · exact (hpq rfl).elim
    · rw [abs_sub_comm, abs_sub_comm (q : ℝ) (p : ℝ)]; exact hlip_of_lt hq_lt rq hrq rp hrp
  exact ⟨restrictUnitQ gRaw, rationalsLipschitz_direct hg_trans hlip_g, hlip_g, hstrict_g⟩

/-- Every Solovay reduction between arbitrary left-c.e. reals is witnessed by a strictly
increasing, Lipschitz continuous $\mathbb{Q}$-translation function. -/
theorem rationalsLipschitz_leftce {α β : ℝ}
    (hlα : IsLeftComputableReal α) (hlβ : IsLeftComputableReal β)
    (hS : SolovayReducible α β) :
    ∃ g : ℚ →. ℚ, SolovayReducibleVia g α β ∧ LipschitzOnQ g (Set.Ico 0 β) ∧ StrictMonoOnQ g := by
  rcases le_or_gt β 0 with hβ | hβ
  · obtain ⟨g₀, hg₀, _⟩ := hS
    obtain rfl : α = 0 := hg₀.eq_zero_of_nonpos hβ
    let gEmpty : ℚ →. ℚ := fun _ ↦ Part.none
    have hg_part : Partrec gEmpty :=
      (Computable.ofOption (Computable.const (none : Option ℚ))).of_eq fun _ ↦ rfl
    have hg_trans : IsQTranslationFun gEmpty β 0 :=
      ⟨hg_part, fun _ _ hr ↦ by simp [gEmpty] at hr,
        fun q hq ↦ absurd (hq.2.trans_le hβ) (not_lt_of_ge (Rat.cast_nonneg.mpr hq.1)),
        by simpa [gEmpty] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℚ ↦ (0 : ℝ)) _ _)⟩
    exact ⟨gEmpty, ⟨hg_trans, 1, fun _ _ _ hr ↦ by simp [gEmpty] at hr⟩,
      ⟨1, zero_lt_one, fun _ _ _ _ _ _ hrp _ _ ↦ by simp [gEmpty] at hrp⟩,
      fun _ _ _ _ hrp _ _ ↦ by simp [gEmpty] at hrp⟩
  · rcases hS with ⟨g₀, hg₀, c, hc⟩
    obtain ⟨hα_Ioc, hβ_Ioc⟩ := hg₀.mem_Ioc_of_pos hβ
    exact rationalsLipschitz_leftce_of_Ioc hα_Ioc hβ_Ioc hlα hlβ ⟨g₀, hg₀, c, hc⟩

/-- Counterexample showing that in the piecewise-linear construction for left-c.e. reals
$\alpha, \beta \in (0, 1)$ with strictly increasing computable sequences $a_n \nearrow \alpha$ and
$b_n \nearrow \beta$ satisfying $0 < a_0$, $0 < b_0$, and $a_{n+1} - a_n < d (b_{n+1} - b_n)$,
extending $g$ constantly by $a_0$ on $[0, b_0)$ yields a Lipschitz $\mathbb{Q}$-translation
function witnessing $\alpha \le_{\mathrm{S}} \beta$ that fails `StrictMonoOnQ`. -/
theorem counterexample_rationalsLipschitz_const_prefix :
    ∃ (α β : ℝ) (d : ℚ) (a b : ℕ → ℚ) (g : ℚ →. ℚ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsLeftComputableReal α ∧ IsLeftComputableReal β ∧
      0 < d ∧ 0 < a 0 ∧ 0 < b 0 ∧ Computable a ∧ Computable b ∧
      StrictMono a ∧ StrictMono b ∧
      Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) ∧
      Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) ∧
      (∀ n : ℕ, a (n + 1) - a n < d * (b (n + 1) - b n)) ∧
      (∀ q ∈ leftCut β, q < b 0 → a 0 ∈ g q) ∧
      (∀ n : ℕ, ∀ q ∈ leftCut β, b n ≤ q → q < b (n + 1) →
        a n + ((a (n + 1) - a n) / (b (n + 1) - b n)) * (q - b n) ∈ g q) ∧
      IsQTranslationFun g β α ∧ SolovayReducibleVia g α β ∧
      LipschitzOnQ g (Set.Ico 0 β) ∧ ¬ StrictMonoOnQ g := by
  let seq : ℕ → ℚ := fun n ↦ 1 / 2 - (2 : ℚ) ^ (-((n + 2 : ℕ) : ℤ))
  have hseq_comp : Computable seq := computable_rat_sub.comp (Computable.const (1 / 2))
    (computable_rat_zpow.comp (Computable.const 2) (primrec_int_neg.to_comp.comp
      (primrec_int_ofNat.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id
        (Computable.const 2)))))
  have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [seq]
    have hlt : (2 : ℚ) ^ (-((n + 3 : ℕ) : ℤ)) < (2 : ℚ) ^ (-((n + 2 : ℕ) : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hseq_tend : Filter.Tendsto (fun n ↦ (seq n : ℝ)) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub (hpow.const_mul (1 / 4 : ℝ))
    rw [mul_zero, sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [seq]; push_cast
    rw [show -((n : ℤ) + 2) = (-2 : ℤ) + -(n : ℤ) by omega, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hseq0 : seq 0 = 1 / 4 := by norm_num [seq]
  have hstep : ∀ n : ℕ, seq (n + 1) - seq n < (2 : ℚ) * (seq (n + 1) - seq n) := fun n ↦ by
    linarith [hseq_strict (Nat.lt_succ_self n)]
  let gOpt : ℚ → Option ℚ := fun q ↦
    bif decide (0 ≤ q) && decide (q < 1 / 2) then some (Max.max (1 / 4) q) else none
  let g : ℚ →. ℚ := fun q ↦ (gOpt q : Part ℚ)
  have hmax_comp : Computable fun q : ℚ ↦ Max.max (1 / 4) q :=
    (Computable.cond (computable_ratLe_bool.comp (Computable.const (1 / 4)) Computable.id)
      Computable.id (Computable.const (1 / 4))).of_eq fun q ↦ by
      change (_root_.cond (decide ((1 / 4 : ℚ) ≤ q)) q (1 / 4)) = Max.max (1 / 4) q
      by_cases h : (1 / 4 : ℚ) ≤ q
      · rw [decide_eq_true h, Bool.cond_true, max_eq_right h]
      · rw [decide_eq_false h, Bool.cond_false, max_eq_left (le_of_not_ge h)]
  have hg_part : Partrec g := Computable.ofOption <| Computable.cond
    (Primrec.and.to_comp.comp (computable_ratLe_bool.comp (Computable.const 0) Computable.id)
      (computable_ratLt_bool.comp Computable.id (Computable.const (1 / 2))))
    (Computable.option_some.comp hmax_comp) (Computable.const none)
  have hg_mem : ∀ {q r : ℚ}, r ∈ g q ↔ (0 ≤ q ∧ q < 1 / 2) ∧ r = Max.max (1 / 4) q := by
    intro q r; dsimp only [g, gOpt]; rw [Part.mem_coe]
    by_cases h0 : 0 ≤ q <;> by_cases h1 : q < 1 / 2
    · rw [decide_eq_true h0, decide_eq_true h1, Bool.and_self, Bool.cond_true, Option.mem_def,
        Option.some.injEq]
      exact ⟨fun hr ↦ ⟨⟨h0, h1⟩, hr.symm⟩, fun ⟨_, hr⟩ ↦ hr.symm⟩
    · rw [decide_eq_true h0, decide_eq_false h1, Bool.and_false, Bool.cond_false]
      exact ⟨fun hr ↦ (Option.not_mem_none r hr).elim, fun ⟨⟨_, hc⟩, _⟩ ↦ (h1 hc).elim⟩
    · rw [decide_eq_false h0, Bool.false_and, Bool.cond_false]
      exact ⟨fun hr ↦ (Option.not_mem_none r hr).elim, fun ⟨⟨hc, _⟩, _⟩ ↦ (h0 hc).elim⟩
    · rw [decide_eq_false h0, Bool.false_and, Bool.cond_false]
      exact ⟨fun hr ↦ (Option.not_mem_none r hr).elim, fun ⟨⟨hc, _⟩, _⟩ ↦ (h0 hc).elim⟩
  have hg_trans : IsQTranslationFun g (1 / 2) (1 / 2) := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro q r hr; rw [hg_mem] at hr; rcases hr with ⟨⟨hq0, hq12⟩, rfl⟩
      exact ⟨hq0, by linarith, le_trans (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith)⟩
    · intro q hq
      have hq12 : q < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by push_cast; exact hq.2)
      refine ⟨Max.max (1 / 4) q, hg_mem.mpr ⟨⟨hq.1, hq12⟩, rfl⟩, ?_⟩
      have hlt_q : Max.max (1 / 4 : ℚ) q < 1 / 2 := max_lt (by norm_num) hq12
      exact (Rat.cast_lt (K := ℝ).mpr hlt_q).trans_eq (by norm_num)
    · have hcont : Filter.Tendsto (fun q : ℚ ↦ (q : ℝ))
          (Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2 : ℝ))))
          (𝓝 (1 / 2 : ℝ)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap
      refine hcont.congr' (Filter.eventually_comap.mpr
        (Filter.Eventually.mono (Ioo_mem_nhdsWithin_Iio (by norm_num : (1 / 4 : ℝ) < 1 / 2)) ?_))
      rintro x ⟨hx_lo, hx_hi⟩ q rfl
      have hq14 : (1 / 4 : ℚ) ≤ q := Rat.cast_le (K := ℝ).mp (by push_cast; exact hx_lo.le)
      have hq12 : q < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by push_cast; exact hx_hi)
      dsimp only [Function.comp_apply]
      rw [evalOrZero_of_mem (hg_mem.mpr ⟨⟨by linarith, hq12⟩, (max_eq_right hq14).symm⟩)]
  have hlip : LipschitzOnQ g (Set.Ico 0 (1 / 2)) := by
    refine lipschitzOnQ_iff_le.mpr ⟨1, zero_le_one, fun p q _ _ rp hrp rq hrq ↦ ?_⟩
    rw [hg_mem] at hrp hrq; rw [hrp.2, hrq.2, one_mul]
    have hcast : ∀ u : ℚ, ((Max.max (1 / 4) u : ℚ) : ℝ) = Max.max (1 / 4 : ℝ) (u : ℝ) :=
      fun u ↦ by push_cast; rfl
    rw [hcast q, hcast p]
    simpa only [max_comm (1 / 4 : ℝ)] using abs_max_sub_max_le_abs (q : ℝ) (p : ℝ) (1 / 4 : ℝ)
  have hlce : IsLeftComputableReal (1 / 2 : ℝ) := by
    simpa using isLeftComputableReal_ratCast (1 / 2)
  refine ⟨1 / 2, 1 / 2, 2, seq, seq, g, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hlce, hlce, by norm_num, by rw [hseq0]; norm_num, by rw [hseq0]; norm_num,
    hseq_comp, hseq_comp, hseq_strict, hseq_strict, hseq_tend, hseq_tend, hstep, ?_, ?_,
    hg_trans, rationalsLipschitz_direct hg_trans hlip, hlip, ?_⟩
  · intro q hq hqb0
    rw [hseq0] at hqb0 ⊢
    exact hg_mem.mpr ⟨⟨hq.1, by linarith⟩, (max_eq_left hqb0.le).symm⟩
  · intro n q hq hbn _
    have hq12 : q < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by push_cast; exact hq.2)
    have hq14 : 1 / 4 ≤ q := by linarith [hseq0 ▸ hseq_strict.monotone (Nat.zero_le n)]
    have hne : seq (n + 1) - seq n ≠ 0 := sub_ne_zero.mpr (hseq_strict (Nat.lt_succ_self n)).ne'
    have hval : seq n + (seq (n + 1) - seq n) / (seq (n + 1) - seq n) * (q - seq n) = q := by
      rw [div_self hne, one_mul, add_sub_cancel]
    rw [hval]
    exact hg_mem.mpr ⟨⟨hq.1, hq12⟩, (max_eq_right hq14).symm⟩
  · intro hstrict
    have h0 : (1 / 4 : ℚ) ∈ g 0 := hg_mem.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num⟩
    have h1 : (1 / 4 : ℚ) ∈ g (1 / 8) := hg_mem.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    exact lt_irrefl (1 / 4 : ℚ) (hstrict (by norm_num : (0 : ℚ) < 1 / 8) _ h0 _ h1)

end SolovayReducibility

end Papers.arxiv_2410_15563
