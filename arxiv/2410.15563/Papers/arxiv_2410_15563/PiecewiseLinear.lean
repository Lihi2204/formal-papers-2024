module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.QTranslation
public import Papers.arxiv_2410_15563.RDefs

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Piecewise-Linear Translation Functions and `Existenzsatz`

This module provides shared Type-2 oracle prefix helpers and formalizes `\label{Existenzsatz}`
from Section 1.4 of Ivan Titov's preprint *Variants of Solovay reducibility*
(`arXiv:2410.15563v1`) under standard Lean axioms:

- **Piecewise-linear interpolation**: `piecewiseLinearApprox` linearly interpolates between
  strictly increasing rational approximations $a_n \nearrow \alpha$ ($a_0 = 0$) and
  $b_n \nearrow \beta$ ($b_0 = 0$) on $[0, \beta)$ and extends constantly outside $[0, \beta)$.
- **Lipschitz interpolation under step-ratio bounds**:
  `exists_lipschitz_rTranslationFun_of_stepRatio` shows that when
  $a_{n+1} - a_n < d (b_{n+1} - b_n)$ ($d > 0$), `piecewiseLinearApprox` is $d$-Lipschitz and
  witnesses `RealSolovayReducible α β`.
- **`Existenzsatz` and boundary behavior**: `exists_rTranslationFun_of_leftce_pos` constructs an
  $\mathbb{R}$-translation function between any positive left-c.e. reals $\alpha, \beta > 0$,
  `exists_rTranslationFun_of_leftce` constructs both an $\mathbb{R}$-translation function $f$
  and a $\mathbb{Q}$-translation function $g$ between any left-c.e. reals
  $\alpha, \beta \in (0, 1]$ agreeing on $\mathrm{LC}(\beta)$, and
  `counterexample_exists_rTranslationFun_at_zero` witnesses failure at $0 \in [0, 1)$.

## Main declarations

- `Papers.arxiv_2410_15563.piecewiseLinearApprox`,
  `Papers.arxiv_2410_15563.exists_lipschitz_rTranslationFun_of_stepRatio`,
  `Papers.arxiv_2410_15563.exists_rTranslationFun_of_leftce_pos`,
  `Papers.arxiv_2410_15563.exists_rTranslationFun_of_leftce`,
  `Papers.arxiv_2410_15563.counterexample_exists_rTranslationFun_at_zero`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v1`, Section 1.4):
  `\label{Existenzsatz}`.

## Formalization Notes

- `\label{Existenzsatz}` (`Artikel.tex`, line 366) quantifies over arbitrary left-c.e. reals,
  whereas at $\alpha = 0$ ($0 < \beta$) `[0, \beta)` cannot map into $[0, 0) = \emptyset$, and at
  $\beta = 0$ ($0 < \alpha$) no $\mathbb{Q}$-translation function to $\alpha$ exists
  (`counterexample_exists_rTranslationFun_at_zero`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open TauCeti.Oracle.Single Computability

/-! ### Shared computability, oracle-prefix, and iterative search helpers -/

section Helpers

lemma computable_encodeRat_std : Computable (Encodable.encode : ℚ → ℕ) :=
  Primrec₂.natPair.to_comp.comp (Computable.encode.comp computable_rat_num) computable_rat_den

/-- Decodes a natural number back to `ℚ` matching `Encodable.encode : ℚ → ℕ`. -/
def decodeRatStd (k : ℕ) : ℚ := Rat.divInt (Denumerable.ofNat ℤ k.unpair.1) k.unpair.2

lemma computable_decodeRatStd : Computable decodeRatStd :=
  computable_divInt.comp ((Primrec.ofNat ℤ).to_comp.comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))

@[simp]
lemma decodeRatStd_encode (q : ℚ) : decodeRatStd (Encodable.encode q) = q := by
  have heq : Encodable.encode q = Nat.pair (@Encodable.encode ℤ Int.encodable q.num) q.den := rfl
  have hz : Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable q.num) = q.num :=
    Equiv.intEquivNat.symm_apply_apply q.num
  rw [heq, decodeRatStd, Nat.unpair_pair, hz]
  exact Rat.num_divInt_den q

/-- Encodes a list of rationals as a natural number. -/
def encRatList (L : List ℚ) : ℕ := Encodable.encode (L.map Encodable.encode)

/-- Decodes a natural number into a list of rationals. -/
def decRatList (m : ℕ) : List ℚ := (Denumerable.ofNat (List ℕ) m).map decodeRatStd

lemma computable_encRatList : Computable encRatList :=
  Computable.encode.comp (Computable.list_map Computable.id
    (computable_encodeRat_std.comp Computable.snd))

lemma computable_decRatList : Computable decRatList :=
  Computable.list_map ((Primrec.ofNat (List ℕ)).to_comp.comp Computable.id)
    (computable_decodeRatStd.comp Computable.snd)

@[simp]
lemma decRatList_encRatList (L : List ℚ) : decRatList (encRatList L) = L := by
  simp only [decRatList, encRatList, Denumerable.ofNat_encode, List.map_map, Function.comp_def,
    decodeRatStd_encode, List.map_id']

lemma computable_ratLe_bool : Computable₂ (fun p q : ℚ ↦ decide (p ≤ q)) := by
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact Computable₂.mk (hb_comp.of_eq fun p ↦ by simp [congrFun hb_eq p])

lemma computable_ratLt_bool : Computable₂ (fun p q : ℚ ↦ decide (p < q)) := by
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  exact Computable₂.mk (hb_comp.of_eq fun p ↦ by simp [congrFun hb_eq p])

lemma computable_rat_pow2_neg : Computable fun k : ℤ ↦ (2 : ℚ) ^ (-k) :=
  computable_rat_zpow.comp (Computable.const (2 : ℚ))
    (primrec_int_neg.to_comp.comp Computable.id)

lemma computable_rat_pow2_neg_nat : Computable fun k : ℕ ↦ (2 : ℚ) ^ (-(k : ℤ)) :=
  computable_rat_pow2_neg.comp (primrec_int_ofNat.to_comp.comp Computable.id)

private lemma two_zpow_neg_eq_double (k : ℤ) : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [show -k = -(k + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring

lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma ioo_mem_nhdsWithin_Iio {a b : ℝ} (h : a < b) :
    Set.Ioo a b ∈ nhdsWithin b (Set.Iio b) := by
  rw [show Set.Ioo a b = Set.Iio b ∩ Set.Ioi a by ext x; exact and_comm]
  exact inter_mem_nhdsWithin (Set.Iio b) (Ioi_mem_nhds h)

lemma ratCast_strictMono_lt' {f : ℕ → ℚ} {x : ℝ} (hf : StrictMono f)
    (htend : Filter.Tendsto (fun n ↦ (f n : ℝ)) Filter.atTop (𝓝 x)) (n : ℕ) :
    (f n : ℝ) < x :=
  (Rat.cast_lt.mpr (hf (Nat.lt_succ_self n))).trans_le (ge_of_tendsto htend
    ((Filter.eventually_ge_atTop (n + 1)).mono fun _ hm ↦ Rat.cast_le.mpr (hf.monotone hm)))

lemma shift_prepend_zero' {x : ℝ} (hx : 0 < x) {f : ℕ → ℚ}
    (hf_comp : Computable f) (hf_strict : StrictMono f)
    (hf_tend : Filter.Tendsto (fun n ↦ (f n : ℝ)) Filter.atTop (𝓝 x)) :
    ∃ f₀ : ℕ → ℚ, f₀ 0 = 0 ∧ Computable f₀ ∧ StrictMono f₀ ∧
      Filter.Tendsto (fun n ↦ (f₀ n : ℝ)) Filter.atTop (𝓝 x) ∧
      ∀ n : ℕ, (f₀ n : ℝ) < x := by
  obtain ⟨N, hN⟩ := (hf_tend.eventually (lt_mem_nhds hx)).exists
  have hN' : 0 < (fun n ↦ f (n + N)) 0 := Rat.cast_lt (K := ℝ).mp (by simpa using hN)
  let f₁ : ℕ → ℚ := fun n ↦ f (n + N)
  have hf₁_comp : Computable f₁ :=
    hf_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N))
  have hf₁_strict : StrictMono f₁ := fun m n hmn ↦ hf_strict (by omega)
  have hf₁_tend : Filter.Tendsto (fun n ↦ (f₁ n : ℝ)) Filter.atTop (𝓝 x) :=
    (Filter.tendsto_add_atTop_iff_nat N).mpr hf_tend
  let f₀ : ℕ → ℚ := fun n ↦ Nat.casesOn n 0 f₁
  have hf₀_strict : StrictMono f₀ := strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => exact hN'
    | succ m => exact hf₁_strict (Nat.lt_succ_self m)
  have hf₀_tend : Filter.Tendsto (fun n ↦ (Rat.cast (f₀ n) : ℝ)) Filter.atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop] at hf₁_tend ⊢
    intro ε hε; obtain ⟨M, hM⟩ := hf₁_tend ε hε
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
    simpa [f₀, Nat.add_comm 1 m] using hM m (by omega)
  exact ⟨f₀, rfl,
    Computable.nat_casesOn Computable.id (Computable.const 0) (hf₁_comp.comp Computable.snd).to₂,
    hf₀_strict, hf₀_tend, ratCast_strictMono_lt' hf₀_strict hf₀_tend⟩

private def partIter' {α : Type*} (x₀ : α) (step : ℕ → α →. α) : ℕ →. α
  | 0 => Part.some x₀
  | n + 1 => (partIter' x₀ step n).bind (step n)

private lemma partrec_partIter' {α : Type*} [Primcodable α] {x₀ : α}
    {step : ℕ → α →. α} (hstep : Partrec₂ step) :
    Partrec (partIter' x₀ step) := by
  have hrec : ∀ k : ℕ,
      Nat.rec (Part.some x₀) (fun y IH ↦ IH.bind (step y)) k = partIter' x₀ step k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => exact congrArg (·.bind (step k)) ih
  exact (Partrec.nat_rec Computable.id (Computable.const x₀).partrec
    (hstep.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun n ↦ hrec n

lemma computable_rfind_iter' {α : Type*} [Primcodable α]
    (x₀ : α) (good : ℕ → α → ℕ → Bool) (step : ℕ → α → ℕ → α)
    (hgood : Computable fun p : (ℕ × α) × ℕ ↦ good p.1.1 p.1.2 p.2)
    (hstep : Computable fun p : (ℕ × α) × ℕ ↦ step p.1.1 p.1.2 p.2)
    (Inv : α → Prop) (hx₀ : Inv x₀)
    (hex : ∀ n x, Inv x → ∃ c, good n x c = true)
    (hinv : ∀ n x c, Inv x → good n x c = true → Inv (step n x c)) :
    ∃ seq : ℕ → α, seq 0 = x₀ ∧ Computable seq ∧
      ∀ n : ℕ, Inv (seq n) ∧ ∃ c, good n (seq n) c = true ∧ seq (n + 1) = step n (seq n) c := by
  have hex_mem : ∀ {p : ℕ → Bool}, (∃ n, p n = true) →
      ∃ n, n ∈ Nat.rfind fun k ↦ Part.some (p k) := fun {p} h ↦
    Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ⟨h.choose, by simp [h.choose_spec], fun _ ↦ trivial⟩)
  have hmem_iff : ∀ {p : ℕ → Bool} {n : ℕ},
      n ∈ Nat.rfind (fun k ↦ Part.some (p k)) ↔ p n = true ∧ ∀ m < n, p m = false := by
    intro p n; rw [Nat.mem_rfind (p := fun k ↦ Part.some (p k))]; simp only [Part.mem_some_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun m hm ↦ (h2 hm).symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun {m} hm ↦ (h2 m hm).symm⟩⟩
  let nextPart : ℕ → α →. α := fun n x ↦
    (Nat.rfind fun c ↦ Part.some (good n x c)).map (step n x)
  have hgood₂ : Partrec₂ fun (na : ℕ × α) (c : ℕ) ↦ Part.some (good na.1 na.2 c) :=
    hgood.partrec
  have hnext_part : Partrec₂ nextPart := (Partrec.rfind hgood₂).map hstep.to₂
  let seqPart : ℕ →. α := partIter' x₀ nextPart
  have hseq_part : Partrec seqPart := partrec_partIter' hnext_part
  have hseq_inv : ∀ n : ℕ, ∃ x ∈ seqPart n, Inv x := by
    intro n; induction n with
    | zero => exact ⟨x₀, Part.mem_some x₀, hx₀⟩
    | succ n ih =>
      obtain ⟨x, hx, hIx⟩ := ih
      obtain ⟨cMin, hcMin⟩ := hex_mem (hex n x hIx)
      refine ⟨step n x cMin, ?_, hinv n x cMin hIx (hmem_iff.mp hcMin).1⟩
      rw [show seqPart (n + 1) = (seqPart n).bind (nextPart n) from rfl, Part.mem_bind_iff]
      exact ⟨x, hx, Part.mem_map _ hcMin⟩
  have hseq_dom : ∀ n : ℕ, (seqPart n).Dom := fun n ↦ (hseq_inv n).choose_spec.1.fst
  let seq : ℕ → α := fun n ↦ (seqPart n).get (hseq_dom n)
  refine ⟨seq, Part.mem_unique (Part.get_mem (hseq_dom 0)) (Part.mem_some x₀),
    Partrec.of_eq_tot hseq_part fun n ↦ Part.get_mem (hseq_dom n), fun n ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, _⟩ := hseq_inv n
    dsimp only [seq]; rwa [Part.mem_unique (Part.get_mem (hseq_dom n)) hx]
  · have hmem : seq (n + 1) ∈ seqPart (n + 1) := Part.get_mem (hseq_dom (n + 1))
    rw [show seqPart (n + 1) = (seqPart n).bind (nextPart n) from rfl, Part.mem_bind_iff] at hmem
    obtain ⟨x, hx, hnext⟩ := hmem
    rw [Part.mem_unique hx (Part.get_mem (hseq_dom n)), Part.mem_map_iff] at hnext
    obtain ⟨cMin, hcMin, hstep_eq⟩ := hnext
    exact ⟨cMin, (hmem_iff.mp hcMin).1, hstep_eq.symm⟩

private lemma eval_comp_eq_some' {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hg : Code.eval O cg x = Part.some y) (hf : Code.eval O cf y = Part.some z) :
    Code.eval O (Code.comp cf cg) x = Part.some z := by
  rw [Code.eval_comp]; exact Part.bind_eq_some_iff.mpr ⟨y, hg, hf⟩

private lemma eval_pair_eq_some' {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hf : Code.eval O cf x = Part.some y) (hg : Code.eval O cg x = Part.some z) :
    Code.eval O (Code.pair cf cg) x = Part.some (Nat.pair y z) :=
  Part.eq_some_iff.mpr (Code.mem_eval_pair.mpr ⟨y, Part.eq_some_iff.mp hf, z,
    Part.eq_some_iff.mp hg, rfl⟩)

private lemma exists_code_of_computable' {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ O x, Code.eval O c x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun O x ↦ by rw [hc O]; rfl⟩

private lemma exists_code_ratPrefix' :
    ∃ c : Code, ∀ (p : ℕ → ℚ) (a k : ℕ),
      Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) c (Nat.pair a k) =
        Part.some (encRatList ((List.range k).map p)) := by
  obtain ⟨c0, hc0⟩ := exists_code_of_computable' (Computable.const (encRatList []))
  obtain ⟨cs, hcs⟩ := exists_code_of_computable' (computable_encRatList.comp
    (Computable.list_append.comp
      (computable_decRatList.comp (Computable.fst.comp Computable.unpair))
      (Computable.list_cons.comp
        (computable_decodeRatStd.comp (Computable.snd.comp Computable.unpair))
        (Computable.const []))))
  refine ⟨Code.prec c0 (Code.comp cs (Code.pair (Code.comp Code.right Code.right)
      (Code.comp Code.oracle (Code.comp Code.left Code.right)))), fun p a k ↦ ?_⟩
  induction k with
  | zero => rw [Code.eval_prec_zero, hc0]; rfl
  | succ k ih =>
    let lk := encRatList ((List.range k).map p)
    let O : ℕ →. ℕ := Computability.encodeRatOracle p
    rw [Code.eval_prec_succ]; refine Part.bind_eq_some_iff.mpr ⟨lk, ih, ?_⟩
    have hr0 : Code.eval O Code.right (Nat.pair a (Nat.pair k lk)) =
        Part.some (Nat.pair k lk) := by
      simpa only [Nat.unpair_pair] using Code.eval_right (O := O) (Nat.pair a (Nat.pair k lk))
    have hr1 : Code.eval O Code.right (Nat.pair k lk) = Part.some lk := by
      simpa only [Nat.unpair_pair] using Code.eval_right (O := O) (Nat.pair k lk)
    have hl1 : Code.eval O Code.left (Nat.pair k lk) = Part.some k := by
      simpa only [Nat.unpair_pair] using Code.eval_left (O := O) (Nat.pair k lk)
    have h1 := eval_comp_eq_some' hr0 hr1
    have horc : Code.eval O Code.oracle k = Part.some (Encodable.encode (p k)) := by simp [O]
    have h2 := eval_comp_eq_some' (eval_comp_eq_some' hr0 hl1) horc
    refine eval_comp_eq_some' (eval_pair_eq_some' h1 h2) ?_
    rw [hcs, List.range_succ, List.map_append, List.map_singleton]
    simp only [lk, Nat.unpair_pair, decRatList_encRatList, decodeRatStd_encode]

lemma exists_code_of_computable_option_on {P : (ℕ → ℚ) → Prop}
    {step : List ℚ → ℕ → Option ℚ} (hstep : Computable₂ step)
    (hdom : ∀ ⦃p : ℕ → ℚ⦄, P p → ∀ n : ℕ, ∃ k : ℕ, (step ((List.range k).map p) n).isSome) :
    ∃ M : TauCeti.Oracle.Single.Code, ∀ ⦃p : ℕ → ℚ⦄, P p → ∀ n : ℕ,
      ∃ r : ℚ, Encodable.encode r ∈ M.eval (Computability.encodeRatOracle p) n ∧
        ∃ k : ℕ, step ((List.range k).map p) n = some r := by
  obtain ⟨cpref, hcpref⟩ := exists_code_ratPrefix'
  have hstepU : Computable fun z : ℕ ↦ step (decRatList z.unpair.2) z.unpair.1 :=
    hstep.comp (computable_decRatList.comp (Computable.snd.comp Computable.unpair))
      (Computable.fst.comp Computable.unpair)
  obtain ⟨ctest, hctest⟩ := exists_code_of_computable'
    (Computable.cond (Primrec.option_isSome.to_comp.comp hstepU)
      (Computable.const (0 : ℕ)) (Computable.const 1))
  obtain ⟨cout, hcout⟩ := exists_code_of_computable' (computable_encodeRat_std.comp
    (Computable.option_getD hstepU (Computable.const (0 : ℚ))))
  let idCode : Code := Code.pair Code.left Code.right
  let t : Code := Code.comp ctest (Code.pair Code.left cpref)
  let kSearch : Code := Code.comp (Code.rfind' t) (Code.pair idCode Code.zero)
  refine ⟨Code.comp cout (Code.pair idCode (Code.comp cpref (Code.pair idCode kSearch))),
    fun p hp n ↦ ?_⟩
  let O : ℕ →. ℕ := Computability.encodeRatOracle p
  have hid : Code.eval O idCode n = Part.some n := by
    simpa only [Nat.pair_unpair] using
      eval_pair_eq_some' (Code.eval_left (O := O) n) (Code.eval_right n)
  have ht : ∀ k : ℕ, Code.eval O t (Nat.pair n k) =
      Part.some (bif (step ((List.range k).map p) n).isSome then 0 else 1) := fun k ↦ by
    have hl : Code.eval O Code.left (Nat.pair n k) = Part.some n := by
      simpa only [Nat.unpair_pair] using Code.eval_left (O := O) (Nat.pair n k)
    refine eval_comp_eq_some' (eval_pair_eq_some' hl (hcpref p n k)) ?_
    rw [hctest]; simp only [Nat.unpair_pair, decRatList_encRatList]
  let k₀ := Nat.find (hdom hp n)
  have hk₀_spec : (step ((List.range k₀).map p) n).isSome = true := Nat.find_spec (hdom hp n)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hk₀_spec
  have hkSearch : Code.eval O kSearch n = Part.some k₀ := by
    refine eval_comp_eq_some' (eval_pair_eq_some' hid (Code.eval_zero n))
      (Part.eq_some_iff.mpr ?_)
    rw [Code.eval_rfind', Part.mem_map_iff]
    refine ⟨k₀, Nat.mem_rfind.mpr ⟨?_, fun {i} hi ↦ ?_⟩, Nat.add_zero k₀⟩
    · simp [ht k₀, hk₀_spec]
    · simp [ht i, Bool.eq_false_iff.mpr (Nat.find_min (hdom hp n) hi)]
  have hpref_k₀ := eval_comp_eq_some' (eval_pair_eq_some' hid hkSearch) (hcpref p n k₀)
  refine ⟨r, Part.eq_some_iff.mp ?_, k₀, hr⟩
  refine eval_comp_eq_some' (eval_pair_eq_some' hid hpref_k₀) ?_
  rw [hcout]; simp only [Nat.unpair_pair, decRatList_encRatList, hr, Option.getD_some]

/-- Searches indices `< n` in order for the first `some` value of `f`. -/
def findSomeUpTo {α : Type*} (f : ℕ → Option α) : ℕ → Option α
  | 0 => none
  | k + 1 => match findSomeUpTo f k with | some r => some r | none => f k

lemma findSomeUpTo_spec {α : Type*} (f : ℕ → Option α) {n : ℕ} {a : α}
    (h : findSomeUpTo f n = some a) : ∃ k < n, f k = some a := by
  induction n with
  | zero => simp [findSomeUpTo] at h
  | succ k ih =>
    rw [findSomeUpTo] at h
    cases hk : findSomeUpTo f k with
    | some r =>
      rw [hk] at h; obtain rfl := Option.some.inj h
      obtain ⟨m, hm, hfm⟩ := ih hk; exact ⟨m, Nat.lt_succ_of_lt hm, hfm⟩
    | none => rw [hk] at h; exact ⟨k, Nat.lt_succ_self k, h⟩

lemma exists_findSomeUpTo_of_lt {α : Type*} (f : ℕ → Option α) {k n : ℕ} (hk : k < n) {a : α}
    (hfa : f k = some a) : ∃ b, findSomeUpTo f n = some b := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [findSomeUpTo]
    cases hm : findSomeUpTo f m with
    | some r => exact ⟨r, rfl⟩
    | none =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact absurd hm (by obtain ⟨b, hb⟩ := ih hlt; simp [hb])
      · exact ⟨a, hfa⟩

lemma computable_findSomeUpTo {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → ℕ → Option β} (hf : Computable₂ f) :
    Computable₂ fun x n ↦ findSomeUpTo (f x) n := by
  let stepFn : (α × ℕ) → ℕ × Option β → Option β :=
    fun xn ka ↦ Option.casesOn ka.2 (f xn.1 ka.1) fun r ↦ some r
  have hsome : Computable₂ fun (_ : (α × ℕ) × (ℕ × Option β)) (r : β) ↦ some r :=
    Computable₂.mk (Primrec.option_some.to_comp.comp Computable.snd)
  have hstep : Computable₂ stepFn :=
    Computable₂.mk <| Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)) hsome
  have hrec := Computable.nat_rec Computable.snd (Computable.const (none : Option β)) hstep
  refine Computable₂.mk <| hrec.of_eq fun ⟨x, n⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [Function.comp_apply] at ih ⊢
    have hst : ∀ y IH, stepFn (x, k + 1) (y, IH) = stepFn (x, k) (y, IH) := fun _ _ ↦ rfl
    simp_rw [hst]; rw [findSomeUpTo]
    rcases hfk : findSomeUpTo (f x) k with _ | val <;> rw [ih.trans hfk]

lemma isEffectiveApprox_of_prefix {w : List ℚ} (hwlen : 0 < w.length)
    (hw : ∀ i (hi : i + 1 < w.length), |w[i + 1] - w[i]| < (2 : ℚ) ^ (-(i : ℤ))) :
    IsEffectiveApprox fun i ↦ if hi : i < w.length then w[i] else w[w.length - 1] := by
  rw [isEffectiveApprox_iff]; intro i
  have hq : |(if hi : i < w.length then w[i] else w[w.length - 1]) -
      (if hi : i + 1 < w.length then w[i + 1] else w[w.length - 1])| < (2 : ℚ) ^ (-(i : ℤ)) := by
    rcases Nat.lt_trichotomy (i + 1) w.length with hlt | heq | hgt
    · simp only [Nat.lt_of_succ_lt hlt, hlt, ↓reduceDIte]; rw [abs_sub_comm]; exact hw i hlt
    · obtain rfl : i = w.length - 1 := by omega
      simp only [show w.length - 1 < w.length by omega,
        show ¬ (w.length - 1 + 1 < w.length) by omega, ↓reduceDIte, sub_self, abs_zero]
      positivity
    · simp only [show ¬ (i < w.length) by omega, show ¬ (i + 1 < w.length) by omega,
        ↓reduceDIte, sub_self, abs_zero]; positivity
  have hreal := Rat.cast_lt (K := ℝ).mpr hq; push_cast at hreal; exact hreal

lemma isEffectiveApprox_extend_real {w : List ℚ} (hwlen : 0 < w.length)
    (hw : ∀ i (hi : i + 1 < w.length), |w[i + 1] - w[i]| < (2 : ℚ) ^ (-(i : ℤ)))
    {z : ℝ} (hz : |z - (w[w.length - 1] : ℝ)| ≤ (2 : ℝ) ^ (-(w.length : ℤ))) :
    ∃ ψ : ℕ → ℚ, (∀ i (hi : i < w.length), ψ i = w[i]) ∧
      IsEffectiveApprox ψ ∧ Filter.Tendsto (fun i ↦ (ψ i : ℝ)) Filter.atTop (𝓝 z) := by
  let ψ : ℕ → ℚ := fun i ↦ if hi : i < w.length then w[i] else
    ((2 * ⌊z * (2 : ℝ) ^ (i + 2)⌋ + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 3))
  have hψ_ge : ∀ i ≥ w.length, |(ψ i : ℝ) - z| ≤ (2 : ℝ) ^ (-((i : ℤ) + 3)) := fun i hi ↦ by
    simp only [ψ, show ¬ (i < w.length) by omega, ↓reduceDIte]
    set y : ℝ := z * (2 : ℝ) ^ (i + 2)
    have hz_eq : z = y * (2 : ℝ) ^ (-((i : ℤ) + 2)) := by
      dsimp only [y]; rw [mul_assoc, ← zpow_natCast (2 : ℝ) (i + 2), ← zpow_add₀ (by norm_num)]
      simp
    have hcast : (((((2 * ⌊y⌋ + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 3)) : ℚ) : ℝ)) =
        (2 * (⌊y⌋ : ℝ) + 1) * (2 : ℝ) ^ (-((i : ℤ) + 3)) := by push_cast; rfl
    rw [hcast, hz_eq, two_zpow_neg_eq_double ((i : ℤ) + 2),
      show -((i : ℤ) + 3) = -(((i : ℤ) + 2) + 1) by omega, abs_le]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(((i : ℤ) + 2) + 1)) := by positivity
    constructor <;> nlinarith [Int.floor_le y, Int.lt_floor_add_one y]
  refine ⟨ψ, fun i hi ↦ by simp [ψ, hi], isEffectiveApprox_iff.mpr fun i ↦ ?_, ?_⟩
  · rcases Nat.lt_trichotomy (i + 1) w.length with hlt | heq | hgt
    · have hq : |ψ i - ψ (i + 1)| < (2 : ℚ) ^ (-(i : ℤ)) := by
        simp only [ψ, Nat.lt_of_succ_lt hlt, hlt, ↓reduceDIte]; rw [abs_sub_comm]; exact hw i hlt
      have hr := Rat.cast_lt (K := ℝ).mpr hq; push_cast at hr; exact hr
    · obtain rfl : i = w.length - 1 := by omega
      have hi : w.length - 1 < w.length := by omega
      have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
      simp only [ψ, hi, hnot, ↓reduceDIte]
      have h1 := hψ_ge (w.length - 1 + 1) (by omega); simp only [ψ, hnot, ↓reduceDIte] at h1
      have htri := abs_sub_le (w[w.length - 1] : ℝ) z (ψ (w.length - 1 + 1) : ℝ)
      simp only [ψ, hnot, ↓reduceDIte] at htri; rw [abs_sub_comm z] at htri
      have hz' : |(w[w.length - 1] : ℝ) - z| ≤ (2 : ℝ) ^ (-(((w.length - 1 : ℕ) : ℤ) + 1)) := by
        rw [abs_sub_comm, show -(((w.length - 1 : ℕ) : ℤ) + 1) = -(w.length : ℤ) by omega]
        exact hz
      have hp1 : (2 : ℝ) ^ (-(((w.length - 1 + 1 : ℕ) : ℤ) + 3)) <
          (2 : ℝ) ^ (-(((w.length - 1 : ℕ) : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-((w.length - 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(((w.length - 1 : ℕ) : ℤ) + 1)) +
          (2 : ℝ) ^ (-(((w.length - 1 : ℕ) : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double ((w.length - 1 : ℕ) : ℤ)]; ring
      linarith
    · have h1 := hψ_ge i (by omega); have h2 := hψ_ge (i + 1) (by omega)
      have htri := abs_sub_le (ψ i : ℝ) z (ψ (i + 1) : ℝ)
      rw [abs_sub_comm z (ψ (i + 1) : ℝ)] at htri
      have hp1 : (2 : ℝ) ^ (-((i : ℤ) + 3)) ≤ (2 : ℝ) ^ (-((i : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp2 : (2 : ℝ) ^ (-(((i + 1 : ℕ) : ℤ) + 3)) < (2 : ℝ) ^ (-((i : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(i : ℤ)) =
          (2 : ℝ) ^ (-((i : ℤ) + 1)) + (2 : ℝ) ^ (-((i : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double i]; ring
      linarith
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
    refine ⟨max N w.length, fun i hi ↦ ?_⟩; rw [Real.dist_eq]
    have hexp : -((i : ℤ) + 3) ≤ -(N : ℤ) := by
      have := le_trans (le_max_left N w.length) hi; omega
    linarith [hψ_ge i (le_trans (le_max_right _ _) hi),
      (zpow_le_zpow_right₀ (by norm_num) hexp).trans_lt hN]

private def evalPrefixQGo (M : Code) (w : List ℚ) : ℕ → Option (List ℚ)
  | 0 => ((Code.evaln (fun z ↦ (w[z]?).map Encodable.encode) w.length M 0).map
      fun d ↦ decodeRatStd d.output).map fun q ↦ [q]
  | n + 1 => (evalPrefixQGo M w n).bind fun qs ↦
      ((Code.evaln (fun z ↦ (w[z]?).map Encodable.encode) w.length M (n + 1)).map
        fun d ↦ decodeRatStd d.output).map fun q ↦ qs ++ [q]

/-- Bounded-fuel evaluation of oracle program `M` on prefix `w` for queries `0..m`. -/
def evalPrefixQ (M : Code) (w : List ℚ) (m : ℕ) : Option (List ℚ) := evalPrefixQGo M w m

lemma evalPrefixQ_eq_some_iff {M : Code} {w : List ℚ} {m : ℕ} {qs : List ℚ} :
    evalPrefixQ M w m = some qs ↔
      qs.length = m + 1 ∧ ∀ i ≤ m, ∃ d : Code.Halt,
        Code.evaln (fun z ↦ (w[z]?).map Encodable.encode) w.length M i = some d ∧
        qs[i]? = some (decodeRatStd d.output) := by
  dsimp only [evalPrefixQ]
  induction m generalizing qs with
  | zero =>
    simp only [evalPrefixQGo, Option.map_eq_some_iff, exists_exists_and_eq_and]
    refine ⟨fun ⟨d, hd, h⟩ ↦ ?_, fun ⟨hlen, hget⟩ ↦ ?_⟩
    · subst h; refine ⟨rfl, fun i hi ↦ ?_⟩; obtain rfl : i = 0 := by omega
      exact ⟨d, hd, rfl⟩
    · obtain ⟨d, hd, hq0⟩ := hget 0 le_rfl
      rcases qs with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simp at hlen
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hq0
        exact ⟨d, hd, by rw [← hq0]⟩
      · simp at hlen
  | succ n ih =>
    simp only [evalPrefixQGo, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      exists_exists_and_eq_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨qs₀, hgo, d, hd, rfl⟩
      obtain ⟨hlen₀, hget₀⟩ := (ih (qs := qs₀)).mp hgo
      refine ⟨by simp [hlen₀], fun i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · obtain ⟨di, hdi, hqi⟩ := hget₀ i (Nat.lt_succ_iff.mp hlt)
        exact ⟨di, hdi, by rw [List.getElem?_append_left (by omega), hqi]⟩
      · exact ⟨d, hd, by rw [List.getElem?_append_right (by omega)]; simp [hlen₀]⟩
    · rintro ⟨hlen, hget⟩
      have hgo : evalPrefixQGo M w n = some (qs.take (n + 1)) :=
        (ih (qs := qs.take (n + 1))).mpr ⟨by simp; omega, fun i hi ↦ by
          obtain ⟨di, hdi, hqi⟩ := hget i (by omega)
          exact ⟨di, hdi, by rw [List.getElem?_take_of_lt (by omega), hqi]⟩⟩
      obtain ⟨d, hd, hqn⟩ := hget (n + 1) le_rfl
      refine ⟨qs.take (n + 1), hgo, d, hd, ?_⟩
      have hval : qs[n + 1]'(by omega) = decodeRatStd d.output :=
        Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hqn)
      have hlast : [qs[n + 1]'(by omega)] = qs.drop (n + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [← hval, hlast, List.take_append_drop]

lemma computable_evalPrefixQ (M : Code) : Computable₂ (evalPrefixQ M) := by
  have horc : Computable fun p : List ℚ × ℕ ↦ p.1.map Encodable.encode :=
    Computable.list_map Computable.fst (computable_encodeRat_std.comp Computable.snd)
  let evFun : List ℚ → ℕ → Option ℚ := fun w i ↦
    (Code.evaln (fun z ↦ (w.map Encodable.encode)[z]?) w.length M i).map
      fun d ↦ decodeRatStd d.output
  have hev : Computable₂ evFun :=
    Computable₂.mk <| Computable.option_map
      (Code.primrec_evaln_list.to_comp.comp
        (horc.pair ((Computable.list_length.comp Computable.fst).pair
          ((Computable.const M).pair Computable.snd))))
      (computable_decodeRatStd.comp (Code.Halt.primrec_output.to_comp.comp Computable.snd))
  let stepFn : (List ℚ × ℕ) → ℕ × Option (List ℚ) → Option (List ℚ) := fun wm nacc ↦
    nacc.2.bind fun qs ↦ (evFun wm.1 (nacc.1 + 1)).map fun q ↦ qs ++ [q]
  have hstep : Computable₂ stepFn :=
    Computable₂.mk <| Computable.option_bind (Computable.snd.comp Computable.snd)
      (Computable.option_map
        (hev.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.succ.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))))
        (Computable.list_append.comp (Computable.snd.comp Computable.fst)
          (Computable.list_cons.comp Computable.snd (Computable.const []))).to₂).to₂
  have hrec := Computable.nat_rec Computable.snd
    (Computable.option_map (hev.comp Computable.fst (Computable.const 0))
      (Computable.list_cons.comp Computable.snd (Computable.const [])).to₂) hstep
  refine Computable₂.mk <| hrec.of_eq fun ⟨w, m⟩ ↦ ?_
  have horc_eq : (fun z ↦ (List.map Encodable.encode w)[z]?) =
      (fun z ↦ Option.map Encodable.encode w[z]?) := funext fun z ↦ List.getElem?_map
  induction m with
  | zero => dsimp only [Function.comp_apply, evalPrefixQ, evalPrefixQGo, evFun]; rw [horc_eq]; rfl
  | succ n ih =>
    dsimp only [Function.comp_apply, evalPrefixQ, evalPrefixQGo, stepFn, evFun] at ih ⊢
    rw [ih, horc_eq]

private def isEffPrefixGo (w : List ℚ) : ℕ → Bool
  | 0 => true
  | k + 1 => isEffPrefixGo w k &&
      decide (|w.getD (k + 1) 0 - w.getD k 0| < (2 : ℚ) ^ (-(k : ℤ)))

/-- Checks whether a nonempty rational prefix `w` satisfies `|w[i+1] - w[i]| < 2^(-i)`. -/
def isEffPrefixBool (w : List ℚ) : Bool :=
  decide (0 < w.length) && isEffPrefixGo w (w.length - 1)

lemma isEffPrefixBool_eq_true_iff (w : List ℚ) :
    isEffPrefixBool w = true ↔
      0 < w.length ∧ ∀ i (hi : i + 1 < w.length), |w[i + 1] - w[i]| < (2 : ℚ) ^ (-(i : ℤ)) := by
  have hgo : ∀ m : ℕ, m ≤ w.length - 1 → (isEffPrefixGo w m = true ↔
      ∀ i (hi : i < m) (hi' : i + 1 < w.length),
        |w[i + 1] - w[i]| < (2 : ℚ) ^ (-(i : ℤ))) := fun m hm ↦ by
    induction m with
    | zero => simp [isEffPrefixGo]
    | succ k ih =>
      have hk_len : k + 1 < w.length := by omega
      rw [isEffPrefixGo, Bool.and_eq_true, ih (Nat.le_of_succ_le hm), decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨hk, hlast⟩ i hi hi'
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact hk i hlt hi'
        · simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
            List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi'), Option.getD_some] using hlast
      · intro hall; refine ⟨fun i hi hi' ↦ hall i (Nat.lt_succ_of_lt hi) hi', ?_⟩
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len,
          List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk_len), Option.getD_some] using
          hall k (Nat.lt_succ_self k) hk_len
  simp only [isEffPrefixBool, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [hgo (w.length - 1) le_rfl]
  exact ⟨fun h i hi ↦ h i (by omega) hi, fun h i _ hi' ↦ h i hi'⟩

lemma computable_isEffPrefixBool : Computable isEffPrefixBool := by
  have hstep : Computable₂ fun (w : List ℚ) (k : ℕ) ↦
      decide (|w.getD (k + 1) 0 - w.getD k 0| < (2 : ℚ) ^ (-(k : ℤ))) :=
    Computable₂.mk <| computable_ratLt_bool.comp
      (computable_rat_abs.comp (computable_rat_sub.comp
        ((Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst
          (Computable.succ.comp Computable.snd))
        ((Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst Computable.snd)))
      (computable_rat_pow2_neg_nat.comp Computable.snd)
  have hgo : Computable fun w : List ℚ ↦ isEffPrefixGo w (w.length - 1) := by
    have hrec := Computable.nat_rec
      (Primrec.nat_sub.to_comp.comp Computable.list_length (Computable.const 1))
      (Computable.const true)
      (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
        (hstep.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
    refine hrec.of_eq fun w ↦ ?_
    generalize w.length - 1 = m; induction m with
    | zero => rfl
    | succ k ih => exact congrArg (· && _) ih
  exact Primrec.and.to_comp.comp
    (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) Computable.list_length) hgo

end Helpers

/-! ### Piecewise-linear interpolation and `Existenzsatz` -/

section PiecewiseLinear

private def segFind (b : ℕ → ℚ) (N : ℕ) (q : ℚ) : ℕ :=
  Nat.find (⟨N, Or.inr (rfl : N = N)⟩ : ∃ n : ℕ, (b n ≤ q ∧ q < b (n + 1)) ∨ n = N)

private lemma segFind_spec {b : ℕ → ℚ} (hb0 : b 0 = 0)
    {N : ℕ} {q : ℚ} (hq0 : 0 ≤ q) (hqN : q < b N) :
    segFind b N q < N ∧ b (segFind b N q) ≤ q ∧ q < b (segFind b N q + 1) := by
  classical
  have hex : ∃ n : ℕ, (b n ≤ q ∧ q < b (n + 1)) ∨ n = N := ⟨N, Or.inr rfl⟩
  let n := Nat.find hex
  have hn_lt : n < N := by
    by_contra hge
    have hnot : ¬ (q < b 0) := by rw [hb0]; exact not_lt_of_ge hq0
    have hlt_ex : ∃ k : ℕ, q < b k := ⟨N, hqN⟩
    let k := Nat.find hlt_ex
    have hk_gt : 0 < k := by
      by_contra hk0; exact hnot ((by omega : k = 0) ▸ Nat.find_spec hlt_ex)
    have hk_le : k ≤ N := Nat.find_min' hlt_ex hqN
    exact Nat.find_min hex ((by omega : k - 1 < N).trans_le (Nat.le_of_not_lt hge))
      (Or.inl ⟨by by_contra hlt_prev
                  exact Nat.find_min hlt_ex (by omega : k - 1 < k) (lt_of_not_ge hlt_prev),
        by rw [Nat.sub_add_cancel hk_gt]; exact Nat.find_spec hlt_ex⟩)
  cases Nat.find_spec hex with
  | inl h => exact ⟨hn_lt, h.1, h.2⟩
  | inr h => exact absurd h (ne_of_lt hn_lt)

/-- Piecewise-linear interpolation of sequences `a b : ℕ → ℚ` with right-tail value `α : ℝ`. -/
noncomputable def piecewiseLinearApprox (a b : ℕ → ℚ) (α x : ℝ) : ℝ :=
  by classical exact
    if h : ∃ n : ℕ, (b n : ℝ) ≤ x ∧ x < (b (n + 1) : ℝ) then
      let n := Nat.find h
      (a n : ℝ) +
        (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) * ((a (n + 1) : ℝ) - (a n : ℝ))
    else if x < 0 then 0 else α

private lemma exists_seg_of_mem_Ico {b : ℕ → ℚ} {β : ℝ} (hb0 : b 0 = 0)
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β))
    {x : ℝ} (hx : x ∈ Set.Ico 0 β) :
    ∃ n : ℕ, (b n : ℝ) ≤ x ∧ x < (b (n + 1) : ℝ) := by
  obtain ⟨N, hN⟩ := (hb_tend.eventually (lt_mem_nhds hx.2)).exists
  have hex : ∃ k : ℕ, x < (b k : ℝ) := ⟨N, hN⟩
  let k := Nat.find hex
  have hk0 : 0 < k := by
    by_contra hk; have h0' : x < (b 0 : ℝ) := (by omega : k = 0) ▸ Nat.find_spec hex
    rw [hb0, Rat.cast_zero] at h0'; exact (not_lt_of_ge hx.1) h0'
  refine ⟨k - 1, ?_, by rw [Nat.sub_add_cancel hk0]; exact Nat.find_spec hex⟩
  by_contra hlt; exact Nat.find_min hex (by omega : k - 1 < k) (lt_of_not_ge hlt)

private lemma piecewiseLinearApprox_eq_seg {a b : ℕ → ℚ} {α x : ℝ}
    (hb_strict : StrictMono b) {n : ℕ} (hlo : (b n : ℝ) ≤ x) (hhi : x < (b (n + 1) : ℝ)) :
    piecewiseLinearApprox a b α x =
      (a n : ℝ) +
        (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) * ((a (n + 1) : ℝ) - (a n : ℝ)) := by
  classical
  have hex : ∃ m : ℕ, (b m : ℝ) ≤ x ∧ x < (b (m + 1) : ℝ) := ⟨n, hlo, hhi⟩
  rw [piecewiseLinearApprox]; split_ifs
  have hfind : Nat.find hex = n := by
    refine le_antisymm (Nat.find_min' hex ⟨hlo, hhi⟩) ?_
    by_contra hlt; have hm := Nat.find_spec hex
    linarith [Rat.cast_le (K := ℝ).mpr (hb_strict.monotone (by omega : Nat.find hex + 1 ≤ n))]
  rw [hfind]

private lemma piecewiseLinearApprox_eq_zero_of_lt {a b : ℕ → ℚ} {α x : ℝ}
    (hb0 : b 0 = 0) (hb_strict : StrictMono b) (hx : x < 0) :
    piecewiseLinearApprox a b α x = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, (b n : ℝ) ≤ x ∧ x < (b (n + 1) : ℝ) := by
    rintro ⟨n, hlo, _⟩
    have h0n : (0 : ℝ) ≤ (b n : ℝ) := by
      rw [← Rat.cast_zero, ← hb0]; exact Rat.cast_le.mpr (hb_strict.monotone (Nat.zero_le n))
    linarith
  rw [piecewiseLinearApprox]; split_ifs; rfl

private lemma piecewiseLinearApprox_eq_of_ge {a b : ℕ → ℚ} {β α x : ℝ}
    (hβ : 0 < β) (hb_strict : StrictMono b)
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β)) (hx : β ≤ x) :
    piecewiseLinearApprox a b α x = α := by
  classical
  have hnot : ¬ ∃ n : ℕ, (b n : ℝ) ≤ x ∧ x < (b (n + 1) : ℝ) :=
    fun ⟨n, _, hhi⟩ ↦ by linarith [ratCast_strictMono_lt' hb_strict hb_tend (n + 1)]
  rw [piecewiseLinearApprox]; split_ifs <;> [linarith; rfl]

private lemma piecewiseLinearApprox_bounds {a b : ℕ → ℚ} {β α : ℝ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha_strict : StrictMono a) (hb_strict : StrictMono b)
    (ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α))
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β))
    {x : ℝ} (hx : x ∈ Set.Ico 0 β) :
    0 ≤ piecewiseLinearApprox a b α x ∧ piecewiseLinearApprox a b α x < α := by
  obtain ⟨n, hlo, hhi⟩ := exists_seg_of_mem_Ico hb0 hb_tend hx
  rw [piecewiseLinearApprox_eq_seg hb_strict hlo hhi]
  have hb_diff : (0 : ℝ) < (b (n + 1) : ℝ) - (b n : ℝ) :=
    sub_pos.mpr (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self n)))
  have ha_diff : (0 : ℝ) < (a (n + 1) : ℝ) - (a n : ℝ) :=
    sub_pos.mpr (Rat.cast_lt.mpr (ha_strict (Nat.lt_succ_self n)))
  have ha_lt : (a (n + 1) : ℝ) < α := ratCast_strictMono_lt' ha_strict ha_tend (n + 1)
  have h0n : (0 : ℝ) ≤ (a n : ℝ) := by
    rw [← Rat.cast_zero, ← ha0]; exact Rat.cast_le.mpr (ha_strict.monotone (Nat.zero_le n))
  have hdiv_nonneg : 0 ≤ (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hlo) hb_diff.le
  have hdiv_lt : (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) < 1 :=
    (div_lt_one hb_diff).mpr (sub_lt_sub_right hhi _)
  refine ⟨by nlinarith, ?_⟩
  have hmul : (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) *
      ((a (n + 1) : ℝ) - (a n : ℝ)) < (a (n + 1) : ℝ) - (a n : ℝ) := by nlinarith
  linarith

private lemma piecewiseLinearApprox_monotone {a b : ℕ → ℚ} {β α : ℝ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha_strict : StrictMono a) (hb_strict : StrictMono b)
    (ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α))
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β)) :
    Monotone (piecewiseLinearApprox a b α) := by
  have hβ : 0 < β := by
    have h0 := ratCast_strictMono_lt' hb_strict hb_tend 0; rwa [hb0, Rat.cast_zero] at h0
  have ha_lt : ∀ n : ℕ, (a n : ℝ) < α := ratCast_strictMono_lt' ha_strict ha_tend
  have hseg_range : ∀ {n : ℕ} {z : ℝ}, (b n : ℝ) ≤ z → z < (b (n + 1) : ℝ) →
      (a n : ℝ) ≤ piecewiseLinearApprox a b α z ∧
        piecewiseLinearApprox a b α z ≤ (a (n + 1) : ℝ) := by
    intro n z hlo hhi; rw [piecewiseLinearApprox_eq_seg hb_strict hlo hhi]
    have hb_diff : (0 : ℝ) < (b (n + 1) : ℝ) - (b n : ℝ) :=
      sub_pos.mpr (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self n)))
    have ha_diff : (0 : ℝ) < (a (n + 1) : ℝ) - (a n : ℝ) :=
      sub_pos.mpr (Rat.cast_lt.mpr (ha_strict (Nat.lt_succ_self n)))
    have hdiv_nonneg : 0 ≤ (z - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) :=
      div_nonneg (sub_nonneg.mpr hlo) hb_diff.le
    have hdiv_le : (z - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) ≤ 1 :=
      (div_le_one hb_diff).mpr (sub_le_sub_right hhi.le _)
    exact ⟨by nlinarith, by nlinarith⟩
  intro x y hxy
  rcases lt_or_ge x 0 with hx0 | hx0 <;> rcases lt_or_ge y 0 with hy0 | hy0
  · rw [piecewiseLinearApprox_eq_zero_of_lt hb0 hb_strict hx0,
      piecewiseLinearApprox_eq_zero_of_lt hb0 hb_strict hy0]
  · rw [piecewiseLinearApprox_eq_zero_of_lt hb0 hb_strict hx0]
    rcases lt_or_ge y β with hyβ | hyβ
    · exact (piecewiseLinearApprox_bounds ha0 hb0 ha_strict hb_strict
        ha_tend hb_tend ⟨hy0, hyβ⟩).1
    · rw [piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hyβ]
      have h0 := ha_lt 0; rw [ha0, Rat.cast_zero] at h0; exact h0.le
  · linarith
  · rcases lt_or_ge x β with hxβ | hxβ <;> rcases lt_or_ge y β with hyβ | hyβ
    · obtain ⟨m, hm_lo, hm_hi⟩ := exists_seg_of_mem_Ico hb0 hb_tend ⟨hx0, hxβ⟩
      obtain ⟨n, hn_lo, hn_hi⟩ := exists_seg_of_mem_Ico hb0 hb_tend ⟨hy0, hyβ⟩
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have h1 := (hseg_range hm_lo hm_hi).2; have h2 := (hseg_range hn_lo hn_hi).1
        have h3 : (a (m + 1) : ℝ) ≤ (a n : ℝ) := Rat.cast_le.mpr (ha_strict.monotone hmn)
        linarith
      · rw [piecewiseLinearApprox_eq_seg hb_strict hm_lo hm_hi,
          piecewiseLinearApprox_eq_seg hb_strict hn_lo hn_hi]
        have hb_diff : (0 : ℝ) < (b (m + 1) : ℝ) - (b m : ℝ) :=
          sub_pos.mpr (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self m)))
        have ha_diff : (0 : ℝ) < (a (m + 1) : ℝ) - (a m : ℝ) :=
          sub_pos.mpr (Rat.cast_lt.mpr (ha_strict (Nat.lt_succ_self m)))
        have hdiv : (x - (b m : ℝ)) / ((b (m + 1) : ℝ) - (b m : ℝ)) ≤
            (y - (b m : ℝ)) / ((b (m + 1) : ℝ) - (b m : ℝ)) :=
          div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hb_diff.le
        nlinarith
      · have h1 : (b (n + 1) : ℝ) ≤ (b m : ℝ) := Rat.cast_le.mpr (hb_strict.monotone hnm)
        linarith
    · rw [piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hyβ]
      exact (piecewiseLinearApprox_bounds ha0 hb0 ha_strict hb_strict
        ha_tend hb_tend ⟨hx0, hxβ⟩).2.le
    · linarith
    · rw [piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hxβ,
        piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hyβ]

private lemma piecewiseLinearApprox_tendsto {a b : ℕ → ℚ} {β α : ℝ}
    (hb0 : b 0 = 0) (ha_strict : StrictMono a) (hb_strict : StrictMono b)
    (ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α))
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β)) :
    Filter.Tendsto (piecewiseLinearApprox a b α) (nhdsWithin β (Set.Iio β)) (𝓝 α) := by
  have ha_lt : ∀ n : ℕ, (a n : ℝ) < α := ratCast_strictMono_lt' ha_strict ha_tend
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := ratCast_strictMono_lt' hb_strict hb_tend
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (ha_tend.eventually (lt_mem_nhds (sub_lt_self α hε))).exists
  refine Filter.Eventually.mono (ioo_mem_nhdsWithin_Iio (hb_lt N)) ?_
  rintro x ⟨hlo, hhi⟩
  have hx0 : 0 ≤ x := by
    have h0 : (0 : ℝ) ≤ (b N : ℝ) := by
      rw [← Rat.cast_zero, ← hb0]; exact Rat.cast_le.mpr (hb_strict.monotone (Nat.zero_le N))
    linarith
  obtain ⟨n, hn_lo, hn_hi⟩ := exists_seg_of_mem_Ico hb0 hb_tend ⟨hx0, hhi⟩
  have hNn : N ≤ n := by
    by_contra hn
    have hle : (b (n + 1) : ℝ) ≤ (b N : ℝ) := Rat.cast_le.mpr (hb_strict.monotone (by omega))
    linarith
  rw [piecewiseLinearApprox_eq_seg hb_strict hn_lo hn_hi, Real.dist_eq, abs_lt]
  have hb_diff : (0 : ℝ) < (b (n + 1) : ℝ) - (b n : ℝ) :=
    sub_pos.mpr (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self n)))
  have ha_diff : (0 : ℝ) < (a (n + 1) : ℝ) - (a n : ℝ) :=
    sub_pos.mpr (Rat.cast_lt.mpr (ha_strict (Nat.lt_succ_self n)))
  have hdiv_nonneg : 0 ≤ (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hn_lo) hb_diff.le
  have hdiv_lt : (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) < 1 :=
    (div_lt_one hb_diff).mpr (sub_lt_sub_right hn_hi _)
  have haNn : (a N : ℝ) ≤ (a n : ℝ) := Rat.cast_le.mpr (ha_strict.monotone hNn)
  have han1 : (a (n + 1) : ℝ) < α := ha_lt (n + 1)
  have hmul_nonneg : 0 ≤ (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) *
      ((a (n + 1) : ℝ) - (a n : ℝ)) := mul_nonneg hdiv_nonneg ha_diff.le
  have hmul_lt : (x - (b n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) *
      ((a (n + 1) : ℝ) - (a n : ℝ)) < (a (n + 1) : ℝ) - (a n : ℝ) := by nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma piecewiseLinearApprox_continuousOn {a b : ℕ → ℚ} {β α : ℝ}
    (hb0 : b 0 = 0) (hb_strict : StrictMono b)
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β)) :
    ContinuousOn (piecewiseLinearApprox a b α) (Set.Ico 0 β) := by
  intro x hx
  obtain ⟨N, hN⟩ := (hb_tend.eventually (lt_mem_nhds hx.2)).exists
  have hN1 : x < (b (N + 1) : ℝ) := hN.trans (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self N)))
  have hcont_seg : ∀ m : ℕ, ContinuousOn (piecewiseLinearApprox a b α)
      (Set.Icc (b m : ℝ) (b (m + 1) : ℝ)) := fun m ↦ by
    let segFun : ℝ → ℝ := fun z ↦
      (a m : ℝ) + (z - (b m : ℝ)) / ((b (m + 1) : ℝ) - (b m : ℝ)) * ((a (m + 1) : ℝ) - (a m : ℝ))
    have hseg_cont : ContinuousOn segFun (Set.Icc (b m : ℝ) (b (m + 1) : ℝ)) := by fun_prop
    refine hseg_cont.congr fun z hz ↦ ?_
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · rw [piecewiseLinearApprox_eq_seg hb_strict le_rfl
        (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self (m + 1))))]
      dsimp only [segFun]
      have hne : ((b (m + 1) : ℝ) - (b m : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self m))))
      rw [div_self hne, one_mul, add_sub_cancel, sub_self, zero_div, zero_mul, add_zero]
    · exact piecewiseLinearApprox_eq_seg hb_strict hz.1 hlt
  have hcont_Icc : ∀ M : ℕ, ContinuousOn (piecewiseLinearApprox a b α)
      (Set.Icc (b 0 : ℝ) (b M : ℝ)) := fun M ↦ by
    induction M with
    | zero => simp [continuousOn_singleton]
    | succ m ih =>
      have h0m : (b 0 : ℝ) ≤ (b m : ℝ) := Rat.cast_le.mpr (hb_strict.monotone (Nat.zero_le m))
      have hmm1 : (b m : ℝ) ≤ (b (m + 1) : ℝ) :=
        Rat.cast_le.mpr (hb_strict.monotone (Nat.le_succ m))
      simpa only [Set.Icc_union_Icc_eq_Icc h0m hmm1] using ih.union_of_isClosed (hcont_seg m)
        isClosed_Icc isClosed_Icc
  have hsub : Set.Ico 0 (b (N + 1) : ℝ) ⊆ Set.Icc (b 0 : ℝ) (b (N + 1) : ℝ) := by
    intro z hz; rw [hb0, Rat.cast_zero]; exact ⟨hz.1, hz.2.le⟩
  have hnhds : Set.Ico (0 : ℝ) (b (N + 1) : ℝ) ∈ nhdsWithin x (Set.Ico 0 β) :=
    nhdsWithin_mono x Set.Ico_subset_Ici_self
      (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hN1))
  exact ((hcont_Icc (N + 1)).mono hsub x ⟨hx.1, hN1⟩).mono_of_mem_nhdsWithin hnhds

private def evalSegRat (a b : ℕ → ℚ) : ℕ → ℚ → ℚ
  | 0, q => a 0 + (q - b 0) / (b 1 - b 0) * (a 1 - a 0)
  | k + 1, q => bif decide (q < b (k + 1)) then evalSegRat a b k q else
      a (k + 1) + (q - b (k + 1)) / (b (k + 2) - b (k + 1)) * (a (k + 2) - a (k + 1))

private lemma computable_evalSegRat {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b) :
    Computable₂ (evalSegRat a b) := by
  let segVal : ℕ → ℚ → ℚ := fun n q ↦
    a n + (q - b n) / (b (n + 1) - b n) * (a (n + 1) - a n)
  have hseg : Computable₂ segVal :=
    Computable₂.mk <| computable_rat_add.comp (ha.comp Computable.fst)
      (computable_rat_mul.comp
        (computable_rat_div.comp
          (computable_rat_sub.comp Computable.snd (hb.comp Computable.fst))
          (computable_rat_sub.comp (hb.comp (Computable.succ.comp Computable.fst))
            (hb.comp Computable.fst)))
        (computable_rat_sub.comp (ha.comp (Computable.succ.comp Computable.fst))
          (ha.comp Computable.fst)))
  have hrec := Computable.nat_rec Computable.fst
    (hseg.comp (Computable.const 0) Computable.snd)
    (Computable.cond
      (computable_ratLt_bool.comp (Computable.snd.comp Computable.fst)
        (hb.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
      (Computable.snd.comp Computable.snd)
      (hseg.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst))).to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨k, q⟩ ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [Function.comp_apply] at ih ⊢
    rw [evalSegRat, ← ih]

private lemma evalSegRat_eq {a b : ℕ → ℚ} (hb_strict : StrictMono b)
    {k n : ℕ} (hnk : n ≤ k) {q : ℚ} (hlo : b n ≤ q) (hhi : q < b (n + 1)) :
    evalSegRat a b k q = a n + (q - b n) / (b (n + 1) - b n) * (a (n + 1) - a n) := by
  induction k with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ k ih =>
    rw [evalSegRat]
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · rw [decide_eq_false (not_lt_of_ge hlo)]; rfl
    · have hqk : q < b (k + 1) := hhi.trans_le (hb_strict.monotone (by omega))
      rw [decide_eq_true hqk]; exact ih (Nat.lt_succ_iff.mp hlt)

private lemma piecewiseLinearApprox_computableOn {a b : ℕ → ℚ} {β α : ℝ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha_comp : Computable a) (hb_comp : Computable b)
    (ha_strict : StrictMono a) (hb_strict : StrictMono b)
    (ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α))
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β)) :
    IsType2ComputableOn (piecewiseLinearApprox a b α) (Set.Ico 0 β) := by
  classical
  have hf_mono : Monotone (piecewiseLinearApprox a b α) :=
    piecewiseLinearApprox_monotone ha0 hb0 ha_strict hb_strict ha_tend hb_tend
  have hf_cont : ContinuousOn (piecewiseLinearApprox a b α) (Set.Ico 0 β) :=
    piecewiseLinearApprox_continuousOn hb0 hb_strict hb_tend
  let getQ : List ℚ → ℕ → ℚ := fun l k ↦ (l[k]?).getD 0
  have hgetQ_comp : Computable₂ getQ :=
    Computable₂.mk <| Computable.option_getD
      (Primrec.list_getElem?.to_comp.comp Computable.fst Computable.snd) (Computable.const 0)
  let checkCode : List ℚ × ℕ → ℕ → Option ℚ := fun pm code ↦
    if code.unpair.1 < pm.1.length then
      let c := getQ pm.1 code.unpair.1
      let rad := (2 : ℚ) ^ (-((code.unpair.1 : ℤ) - 1))
      let u := if (0 : ℚ) < c - rad then c - rad else 0
      let v := c + rad
      if v < b (code.unpair.2 + 1) then
        let valU := evalSegRat a b code.unpair.2 u
        let valV := evalSegRat a b code.unpair.2 v
        if valV - valU < (2 : ℚ) ^ (-((pm.2 : ℤ) + 2)) then some ((valU + valV) / 2) else none
      else none
    else none
  have hcheck_comp : Computable₂ checkCode := by
    let P := (List ℚ × ℕ) × ℕ
    have hpref : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
    have hm : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
    have hk : Computable fun p : P ↦ p.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hN : Computable fun p : P ↦ p.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hc : Computable fun p : P ↦ getQ p.1.1 p.2.unpair.1 := hgetQ_comp.comp hpref hk
    have hrad : Computable fun p : P ↦ (2 : ℚ) ^ (-((p.2.unpair.1 : ℤ) - 1)) :=
      computable_rat_pow2_neg.comp
        (primrec_int_sub.to_comp.comp (primrec_int_ofNat.to_comp.comp hk) (Computable.const 1))
    have hsub := computable_rat_sub.comp hc hrad
    have hu := Computable.cond (computable_ratLt_bool.comp (Computable.const 0) hsub)
      hsub (Computable.const 0)
    have hv := computable_rat_add.comp hc hrad
    have hev := computable_evalSegRat ha_comp hb_comp
    have hvalU := hev.comp hN hu
    have hvalV := hev.comp hN hv
    have htol : Computable fun p : P ↦ (2 : ℚ) ^ (-((p.1.2 : ℤ) + 2)) :=
      computable_rat_pow2_neg.comp
        (primrec_int_add.to_comp.comp (primrec_int_ofNat.to_comp.comp hm) (Computable.const 2))
    have hbody := Computable.cond
      (computable_ratLt_bool.comp hv (hb_comp.comp (Computable.succ.comp hN)))
      (Computable.cond (computable_ratLt_bool.comp (computable_rat_sub.comp hvalV hvalU) htol)
        (Primrec.option_some.to_comp.comp (computable_rat_div.comp
          (computable_rat_add.comp hvalU hvalV) (Computable.const 2)))
        (Computable.const none))
      (Computable.const none)
    exact Computable₂.mk <| (Computable.cond
      (Primrec.nat_lt.decide.to_comp.comp hk (Computable.list_length.comp hpref))
      hbody (Computable.const none)).of_eq fun p ↦ by
      simp only [checkCode, Bool.cond_decide]
  let step : List ℚ → ℕ → Option ℚ := fun pref m ↦ findSomeUpTo (checkCode (pref, m)) pref.length
  have hstep_comp : Computable₂ step :=
    Computable₂.mk <| (computable_findSomeUpTo hcheck_comp).comp
      (Computable.fst.pair Computable.snd) (Computable.list_length.comp Computable.fst)
  have hcheck_spec : ∀ {pref : List ℚ} {m code : ℕ} {r : ℚ} {x : ℝ}
      (hx : x ∈ Set.Ico 0 β) (hpref : ∀ k (hk : k < pref.length),
        |x - (pref[k] : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) - 1))),
      checkCode (pref, m) code = some r →
        |(r : ℝ) - piecewiseLinearApprox a b α x| < (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    intro pref m code r x hx hpref hchk
    dsimp only [checkCode] at hchk
    by_cases hk : code.unpair.1 < pref.length
    · set k := code.unpair.1; set N := code.unpair.2
      have hget : getQ pref k = pref[k] := by simp [getQ, List.getElem?_eq_getElem hk]
      simp only [hk, ↓reduceIte, hget] at hchk
      set c := pref[k]; set rad := (2 : ℚ) ^ (-((k : ℤ) - 1))
      set u : ℚ := if (0 : ℚ) < c - rad then c - rad else 0; set v : ℚ := c + rad
      by_cases hv : v < b (N + 1)
      · simp only [hv, ↓reduceIte] at hchk
        by_cases htol : evalSegRat a b N v - evalSegRat a b N u < (2 : ℚ) ^ (-((m : ℤ) + 2))
        · simp only [htol, ↓reduceIte] at hchk
          obtain rfl : r = (evalSegRat a b N u + evalSegRat a b N v) / 2 :=
            (Option.some.inj hchk).symm
          have hu_eq : u = max (0 : ℚ) (c - rad) := by
            dsimp only [u]; split_ifs with h
            · exact (max_eq_right h.le).symm
            · exact (max_eq_left (le_of_not_gt h)).symm
          have hdist := hpref k hk; rw [abs_lt] at hdist
          have hux : (u : ℝ) ≤ x := by
            rw [hu_eq, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat]
            exact max_le hx.1 (by linarith)
          have hxv : x ≤ (v : ℝ) := by
            dsimp only [v, rad]; rw [Rat.cast_add, Rat.cast_zpow, Rat.cast_ofNat]; linarith
          have hu0 : 0 ≤ u := hu_eq ▸ le_max_left _ _
          have huv : u ≤ v := Rat.cast_le (K := ℝ).mp (hux.trans hxv)
          obtain ⟨hnuN, hulo, huhi⟩ :=
            segFind_spec hb0 (N := N + 1) (q := u) hu0 (huv.trans_lt hv)
          obtain ⟨hnvN, hvlo, hvhi⟩ :=
            segFind_spec hb0 (N := N + 1) (q := v) (hu0.trans huv) hv
          have hevU : (evalSegRat a b N u : ℝ) = piecewiseLinearApprox a b α (u : ℝ) := by
            rw [evalSegRat_eq hb_strict (by omega : segFind b (N + 1) u ≤ N) hulo huhi,
              piecewiseLinearApprox_eq_seg hb_strict
                (Rat.cast_le.mpr hulo) (Rat.cast_lt.mpr huhi)]
            push_cast; rfl
          have hevV : (evalSegRat a b N v : ℝ) = piecewiseLinearApprox a b α (v : ℝ) := by
            rw [evalSegRat_eq hb_strict (by omega : segFind b (N + 1) v ≤ N) hvlo hvhi,
              piecewiseLinearApprox_eq_seg hb_strict
                (Rat.cast_le.mpr hvlo) (Rat.cast_lt.mpr hvhi)]
            push_cast; rfl
          have htol' : (evalSegRat a b N v : ℝ) - (evalSegRat a b N u : ℝ) <
              (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
            have h := Rat.cast_lt (K := ℝ).mpr htol; push_cast at h; exact h
          rw [hevU, hevV] at htol'
          have hfu_le : piecewiseLinearApprox a b α (u : ℝ) ≤
              piecewiseLinearApprox a b α x := hf_mono hux
          have hfx_le : piecewiseLinearApprox a b α x ≤
              piecewiseLinearApprox a b α (v : ℝ) := hf_mono hxv
          have hrcast : (((evalSegRat a b N u + evalSegRat a b N v) / 2 : ℚ) : ℝ) =
              (piecewiseLinearApprox a b α (u : ℝ) +
                piecewiseLinearApprox a b α (v : ℝ)) / 2 := by
            push_cast; rw [hevU, hevV]
          rw [hrcast, abs_lt]; constructor <;> linarith
        · simp only [htol, ↓reduceIte] at hchk; exact absurd hchk (Option.some_ne_none _).symm
      · simp only [hv, ↓reduceIte] at hchk; exact absurd hchk (Option.some_ne_none _).symm
    · simp only [hk, ↓reduceIte] at hchk; exact absurd hchk (Option.some_ne_none _).symm
  let P : (ℕ → ℚ) → Prop := fun p ↦
    ∃ x ∈ Set.Ico 0 β, IsEffectiveApprox p ∧ Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop (𝓝 x)
  have hdom : ∀ ⦃p : ℕ → ℚ⦄, P p → ∀ m : ℕ, ∃ L : ℕ, (step ((List.range L).map p) m).isSome := by
    rintro p ⟨x, hx, hpeff, hptend⟩ m
    obtain ⟨N, hN⟩ := (hb_tend.eventually (lt_mem_nhds hx.2)).exists
    have hN1 : x < (b (N + 1) : ℝ) :=
      hN.trans (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self N)))
    have hcont_at := (hf_cont x hx).tendsto; rw [Metric.tendsto_nhdsWithin_nhds] at hcont_at
    obtain ⟨δ, hδ, hδ_spec⟩ := hcont_at ((2 : ℝ) ^ (-((m : ℤ) + 3))) (by positivity)
    have hrad_tend :
        Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-((k : ℤ) - 1))) Filter.atTop (𝓝 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      refine tendsto_two_zpow_neg.congr fun k ↦ ?_; congr 1; push_cast; omega
    have hv_tend : Filter.Tendsto
        (fun k : ℕ ↦ (p k : ℝ) + (2 : ℝ) ^ (-((k : ℤ) - 1))) Filter.atTop (𝓝 x) := by
      simpa only [add_zero] using hptend.add hrad_tend
    obtain ⟨k, hk_b, hk_rad⟩ :=
      ((hv_tend.eventually (gt_mem_nhds hN1)).and
        (hrad_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)))).exists
    let code := Nat.pair k N; let L := max k code + 1
    refine ⟨L, Option.isSome_iff_exists.mpr ?_⟩
    have hchk : ∃ r, checkCode ((List.range L).map p, m) code = some r := by
      dsimp only [checkCode, code]
      have hk_len : k < ((List.range L).map p).length := by
        simp only [List.length_map, List.length_range]; omega
      have hget : getQ ((List.range L).map p) k = p k := by simp [getQ, show k < L by omega]
      simp only [Nat.unpair_pair, hk_len, ↓reduceIte, hget]
      set rad := (2 : ℚ) ^ (-((k : ℤ) - 1))
      set u := max (0 : ℚ) (p k - rad); set v := p k + rad
      have hv_lt : v < b (N + 1) := by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast [v, rad]; exact hk_b
      have hdist_k := hpeff.abs_sub_lt hptend k; rw [abs_lt] at hdist_k
      have hux : (u : ℝ) ≤ x := by
        dsimp only [u, rad]
        rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat]
        exact max_le hx.1 (by linarith)
      have hxv : x ≤ (v : ℝ) := by
        dsimp only [v, rad]; rw [Rat.cast_add, Rat.cast_zpow, Rat.cast_ofNat]; linarith
      have hu0 : 0 ≤ u := le_max_left _ _
      have huv : u ≤ v := Rat.cast_le (K := ℝ).mp (hux.trans hxv)
      obtain ⟨hnuN, hulo, huhi⟩ := segFind_spec hb0 (N := N + 1) (q := u) hu0 (huv.trans_lt hv_lt)
      obtain ⟨hnvN, hvlo, hvhi⟩ := segFind_spec hb0 (N := N + 1) (q := v) (hu0.trans huv) hv_lt
      have hevU : (evalSegRat a b N u : ℝ) = piecewiseLinearApprox a b α (u : ℝ) := by
        rw [evalSegRat_eq hb_strict (by omega : segFind b (N + 1) u ≤ N) hulo huhi,
          piecewiseLinearApprox_eq_seg hb_strict (Rat.cast_le.mpr hulo) (Rat.cast_lt.mpr huhi)]
        push_cast; rfl
      have hevV : (evalSegRat a b N v : ℝ) = piecewiseLinearApprox a b α (v : ℝ) := by
        rw [evalSegRat_eq hb_strict (by omega : segFind b (N + 1) v ≤ N) hvlo hvhi,
          piecewiseLinearApprox_eq_seg hb_strict (Rat.cast_le.mpr hvlo) (Rat.cast_lt.mpr hvhi)]
        push_cast; rfl
      have hu_mem : (u : ℝ) ∈ Set.Ico 0 β := ⟨Rat.cast_nonneg.mpr hu0, hux.trans_lt hx.2⟩
      have hv_mem : (v : ℝ) ∈ Set.Ico 0 β := ⟨Rat.cast_nonneg.mpr (hu0.trans huv),
        (Rat.cast_lt.mpr hv_lt).trans (ratCast_strictMono_lt' hb_strict hb_tend (N + 1))⟩
      have hdu : dist (u : ℝ) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hux), neg_sub]
        have hsub : (p k : ℝ) - (2 : ℝ) ^ (-((k : ℤ) - 1)) ≤ (u : ℝ) := by
          dsimp only [u, rad]
          rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat]
          exact le_max_right _ _
        linarith
      have hdv : dist (v : ℝ) x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxv)]
        have h1 : (v : ℝ) - x ≤ 2 * (2 : ℝ) ^ (-((k : ℤ) - 1)) := by
          dsimp only [v, rad]; rw [Rat.cast_add, Rat.cast_zpow, Rat.cast_ofNat]; linarith
        linarith
      have hfu := hδ_spec hu_mem hdu; have hfv := hδ_spec hv_mem hdv
      rw [Real.dist_eq, abs_lt] at hfu hfv
      have htol_lt : evalSegRat a b N v - evalSegRat a b N u < (2 : ℚ) ^ (-((m : ℤ) + 2)) := by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; rw [hevU, hevV]
        have hpow : (2 : ℝ) ^ (-((m : ℤ) + 2)) =
            (2 : ℝ) ^ (-((m : ℤ) + 3)) + (2 : ℝ) ^ (-((m : ℤ) + 3)) := by
          rw [two_zpow_neg_eq_double ((m : ℤ) + 2),
            show -(((m : ℤ) + 2) + 1) = -((m : ℤ) + 3) by omega, two_mul]
        linarith
      have hu_ite : (if (0 : ℚ) < p k - rad then p k - rad else 0) = u := by
        dsimp only [u]; split_ifs with h
        · exact (max_eq_right h.le).symm
        · exact (max_eq_left (le_of_not_gt h)).symm
      rw [hu_ite]; simp only [hv_lt, htol_lt, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := hchk
    exact exists_findSomeUpTo_of_lt (checkCode ((List.range L).map p, m))
      (by simp only [List.length_map, List.length_range]; omega) hr
  obtain ⟨M, hM⟩ := exists_code_of_computable_option_on hstep_comp hdom
  refine isType2ComputableOn_iff.mpr ⟨M, type2ComputesOn_iff.mpr fun x hx p hpeff hptend ↦ ?_⟩
  choose q hqmem hqstep using hM ⟨x, hx, hpeff, hptend⟩
  have hq_dist : ∀ m : ℕ, |(q m : ℝ) - piecewiseLinearApprox a b α x| <
      (2 : ℝ) ^ (-((m : ℤ) + 2)) := fun m ↦ by
    obtain ⟨L, hL⟩ := hqstep m; obtain ⟨code, hcode_lt, hchk⟩ := findSomeUpTo_spec _ hL
    rw [List.length_map, List.length_range] at hcode_lt
    refine hcheck_spec hx (fun k hk ↦ ?_) hchk
    rw [List.length_map, List.length_range] at hk
    have hpk : ((List.range L).map p)[k] = p k := by simp
    rw [hpk]; exact hpeff.abs_sub_lt hptend k
  refine ⟨q, isEffectiveApprox_iff.mpr fun m ↦ ?_,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hqmem⟩
  · have h1 := hq_dist m; have h2 := hq_dist (m + 1)
    have htri := abs_sub_le (q m : ℝ) (piecewiseLinearApprox a b α x) (q (m + 1) : ℝ)
    rw [abs_sub_comm (piecewiseLinearApprox a b α x) (q (m + 1) : ℝ)] at htri
    have hp1 : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp2 : (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 2)) < (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) =
        (2 : ℝ) ^ (-((m : ℤ) + 1)) + (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
      rw [two_zpow_neg_eq_double m]; ring
    linarith
  · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun m hm ↦ ?_⟩; rw [Real.dist_eq]
    linarith [hq_dist m,
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : -((m : ℤ) + 2) ≤ -(N : ℤ)))]

private lemma piecewiseLinearApprox_lipschitz {a b : ℕ → ℚ} {β α : ℝ} {d : ℚ}
    (hd : 0 < d) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha_strict : StrictMono a) (hb_strict : StrictMono b)
    (ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α))
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β))
    (hstep : ∀ n : ℕ, a (n + 1) - a n < d * (b (n + 1) - b n)) :
    LipschitzWith ⟨(d : ℝ), Rat.cast_nonneg.mpr hd.le⟩ (piecewiseLinearApprox a b α) := by
  have hβ : 0 < β := by
    have h0 := ratCast_strictMono_lt' hb_strict hb_tend 0; rwa [hb0, Rat.cast_zero] at h0
  have hd_real : (0 : ℝ) < (d : ℝ) := Rat.cast_pos.mpr hd
  have hslope : ∀ n : ℕ, ((a (n + 1) : ℝ) - (a n : ℝ)) / ((b (n + 1) : ℝ) - (b n : ℝ)) ≤ d :=
    fun n ↦ by
      rw [div_le_iff₀ (sub_pos.mpr (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self n))))]
      have h := Rat.cast_lt (K := ℝ).mpr (hstep n); push_cast at h; exact h.le
  have hf_mono : Monotone (piecewiseLinearApprox a b α) :=
    piecewiseLinearApprox_monotone ha0 hb0 ha_strict hb_strict ha_tend hb_tend
  have hIco_lip : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y < β →
      piecewiseLinearApprox a b α y - piecewiseLinearApprox a b α x ≤ (d : ℝ) * (y - x) := by
    intro x y hx0 hxy hyβ
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_seg_of_mem_Ico hb0 hb_tend ⟨hx0, hxy.trans_lt hyβ⟩
    obtain ⟨n, hn_lo, hn_hi⟩ := exists_seg_of_mem_Ico hb0 hb_tend ⟨hx0.trans hxy, hyβ⟩
    have hmn : m ≤ n := by
      by_contra hnm
      linarith [Rat.cast_le (K := ℝ).mpr (hb_strict.monotone (by omega : n + 1 ≤ m))]
    have hseg_diff : ∀ {k : ℕ} {u v : ℝ}, (b k : ℝ) ≤ u → u ≤ v → v ≤ (b (k + 1) : ℝ) →
        ((a k : ℝ) + (v - (b k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ)) *
          ((a (k + 1) : ℝ) - (a k : ℝ))) -
        ((a k : ℝ) + (u - (b k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ)) *
          ((a (k + 1) : ℝ) - (a k : ℝ))) ≤ (d : ℝ) * (v - u) := by
      intro k u v _ huv _
      have hring : ((a k : ℝ) + (v - (b k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ)) *
          ((a (k + 1) : ℝ) - (a k : ℝ))) -
          ((a k : ℝ) + (u - (b k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ)) *
          ((a (k + 1) : ℝ) - (a k : ℝ))) =
          (((a (k + 1) : ℝ) - (a k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ))) * (v - u) := by ring
      rw [hring]; exact mul_le_mul_of_nonneg_right (hslope k) (sub_nonneg.mpr huv)
    have hseg_Icc : ∀ {k : ℕ} {z : ℝ}, (b k : ℝ) ≤ z → z ≤ (b (k + 1) : ℝ) →
        piecewiseLinearApprox a b α z = (a k : ℝ) +
          (z - (b k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ)) * ((a (k + 1) : ℝ) - (a k : ℝ)) := by
      intro k z hlo hhi
      rcases eq_or_lt_of_le hhi with rfl | hlt
      · rw [piecewiseLinearApprox_eq_seg hb_strict le_rfl
          (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self (k + 1))))]
        have hne : ((b (k + 1) : ℝ) - (b k : ℝ)) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self k))))
        rw [div_self hne, one_mul, add_sub_cancel, sub_self, zero_div, zero_mul, add_zero]
      · exact piecewiseLinearApprox_eq_seg hb_strict hlo hlt
    have hmulti : ∀ (t k : ℕ) {u v : ℝ}, (b k : ℝ) ≤ u → u < (b (k + 1) : ℝ) →
        (b (k + t) : ℝ) ≤ v → v ≤ (b (k + t + 1) : ℝ) → u ≤ v →
        piecewiseLinearApprox a b α v - piecewiseLinearApprox a b α u ≤ (d : ℝ) * (v - u) := by
      intro t; induction t with
      | zero =>
        intro k u v hu_lo hu_hi hv_lo hv_hi huv
        simp only [add_zero] at hv_lo hv_hi
        rw [piecewiseLinearApprox_eq_seg hb_strict hu_lo hu_hi, hseg_Icc hv_lo hv_hi]
        exact hseg_diff hu_lo huv hv_hi
      | succ t ih =>
        intro k u v hu_lo hu_hi hv_lo hv_hi _
        have h1 : piecewiseLinearApprox a b α (b (k + t + 1) : ℝ) -
            piecewiseLinearApprox a b α u ≤ (d : ℝ) * ((b (k + t + 1) : ℝ) - u) :=
          ih k hu_lo hu_hi (Rat.cast_le.mpr (hb_strict.monotone (by omega))) le_rfl
            (hu_hi.le.trans (Rat.cast_le.mpr (hb_strict.monotone (by omega))))
        have h2 : piecewiseLinearApprox a b α v -
            piecewiseLinearApprox a b α (b (k + t + 1) : ℝ) ≤
            (d : ℝ) * (v - (b (k + t + 1) : ℝ)) := by
          rw [hseg_Icc hv_lo hv_hi,
            hseg_Icc le_rfl (Rat.cast_le.mpr (hb_strict.monotone (by omega)))]
          exact hseg_diff le_rfl hv_lo hv_hi
        linarith
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hmulti t m hm_lo hm_hi hn_lo hn_hi.le hxy
  have hle_all : ∀ ⦃x y : ℝ⦄, x ≤ y →
      piecewiseLinearApprox a b α y - piecewiseLinearApprox a b α x ≤ (d : ℝ) * (y - x) := by
    intro x y hxy
    rcases lt_or_ge x 0 with hx0 | hx0 <;> rcases lt_or_ge y 0 with hy0 | hy0
    · rw [piecewiseLinearApprox_eq_zero_of_lt hb0 hb_strict hx0,
        piecewiseLinearApprox_eq_zero_of_lt hb0 hb_strict hy0, sub_self]
      exact mul_nonneg hd_real.le (sub_nonneg.mpr hxy)
    · rw [piecewiseLinearApprox_eq_zero_of_lt hb0 hb_strict hx0, sub_zero]
      have h0 : piecewiseLinearApprox a b α 0 = 0 := by
        rw [piecewiseLinearApprox_eq_seg hb_strict (by rw [hb0, Rat.cast_zero])
          (by rw [← Rat.cast_zero, ← hb0]; exact Rat.cast_lt.mpr (hb_strict zero_lt_one)),
          ha0, hb0]; simp
      rcases lt_or_ge y β with hyβ | hyβ
      · calc piecewiseLinearApprox a b α y
            = piecewiseLinearApprox a b α y - piecewiseLinearApprox a b α 0 := by
              rw [h0, sub_zero]
          _ ≤ (d : ℝ) * (y - 0) := hIco_lip le_rfl hy0 hyβ
          _ ≤ (d : ℝ) * (y - x) := by
            rw [sub_zero]; exact mul_le_mul_of_nonneg_left (by linarith) hd_real.le
      · rw [piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hyβ]
        have hsub : Filter.Tendsto (fun z : ℝ ↦ z - 0)
            (nhdsWithin β (Set.Iio β)) (𝓝 (β - 0)) :=
          continuousAt_id.continuousWithinAt.sub tendsto_const_nhds
        have htend_diff : Filter.Tendsto
            (fun z ↦ (d : ℝ) * (z - 0) - piecewiseLinearApprox a b α z)
            (nhdsWithin β (Set.Iio β)) (𝓝 ((d : ℝ) * (β - 0) - α)) :=
          (tendsto_const_nhds.mul hsub).sub
            (piecewiseLinearApprox_tendsto hb0 ha_strict hb_strict ha_tend hb_tend)
        have hnonneg : 0 ≤ (d : ℝ) * β - α := by
          have hnonneg' : 0 ≤ (d : ℝ) * (β - 0) - α := by
            refine ge_of_tendsto htend_diff
              (Filter.Eventually.mono (ioo_mem_nhdsWithin_Iio hβ) ?_)
            rintro z ⟨hz0, hzβ⟩
            have h := hIco_lip le_rfl hz0.le hzβ
            rw [h0, sub_zero] at h; linarith
          rwa [sub_zero] at hnonneg'
        nlinarith
    · linarith
    · rcases lt_or_ge x β with hxβ | hxβ <;> rcases lt_or_ge y β with hyβ | hyβ
      · exact hIco_lip hx0 hxy hyβ
      · rw [piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hyβ]
        have htend_diff : Filter.Tendsto
            (fun z ↦ piecewiseLinearApprox a b α z - piecewiseLinearApprox a b α x -
              (d : ℝ) * (z - x))
            (nhdsWithin β (Set.Iio β))
            (𝓝 (α - piecewiseLinearApprox a b α x - (d : ℝ) * (β - x))) :=
          ((piecewiseLinearApprox_tendsto hb0 ha_strict hb_strict ha_tend hb_tend).sub
            tendsto_const_nhds).sub
            (tendsto_const_nhds.mul (continuousAt_id.continuousWithinAt.sub tendsto_const_nhds))
        have hle_β : α - piecewiseLinearApprox a b α x ≤ (d : ℝ) * (β - x) := by
          have hnonpos : α - piecewiseLinearApprox a b α x - (d : ℝ) * (β - x) ≤ 0 := by
            refine le_of_tendsto htend_diff
              (Filter.Eventually.mono (ioo_mem_nhdsWithin_Iio hxβ) ?_)
            rintro z ⟨hxz, hzβ⟩; exact sub_nonpos.mpr (hIco_lip hx0 hxz.le hzβ)
          linarith
        nlinarith
      · linarith
      · rw [piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hxβ,
          piecewiseLinearApprox_eq_of_ge hβ hb_strict hb_tend hyβ, sub_self]
        exact mul_nonneg hd_real.le (sub_nonneg.mpr hxy)
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |piecewiseLinearApprox a b α x - piecewiseLinearApprox a b α y| ≤ (d : ℝ) * |x - y|
  rcases le_total x y with hxy | hyx
  · rw [← abs_neg, neg_sub, ← abs_neg (x - y), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr (hf_mono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle_all hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_all hyx

/-- Given left-c.e. approximations `a ↗ α` and `b ↗ β` with `a 0 = 0`, `b 0 = 0`, and bounded
step ratios `a (n + 1) - a n < d * (b (n + 1) - b n)`, their piecewise-linear interpolation is a
Lipschitz continuous $\mathbb{R}$-translation function witnessing `RealSolovayReducible α β`. -/
theorem exists_lipschitz_rTranslationFun_of_stepRatio {α β : ℝ} {d : ℚ} (hd : 0 < d)
    {a b : ℕ → ℚ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha_comp : Computable a) (hb_comp : Computable b)
    (ha_strict : StrictMono a) (hb_strict : StrictMono b)
    (ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α))
    (hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β))
    (hstep : ∀ n : ℕ, a (n + 1) - a n < d * (b (n + 1) - b n)) :
    RealSolovayReducible α β :=
  realSolovayReducible_iff.mpr
    ⟨piecewiseLinearApprox a b α,
      ⟨⟨(d : ℝ), Rat.cast_nonneg.mpr hd.le⟩,
        piecewiseLinearApprox_lipschitz hd ha0 hb0 ha_strict hb_strict ha_tend hb_tend hstep⟩,
      isRTranslationFun_iff.mpr
        ⟨piecewiseLinearApprox_computableOn ha0 hb0 ha_comp hb_comp
            ha_strict hb_strict ha_tend hb_tend,
          fun _ hx ↦ piecewiseLinearApprox_bounds ha0 hb0 ha_strict hb_strict ha_tend hb_tend hx,
          piecewiseLinearApprox_tendsto hb0 ha_strict hb_strict ha_tend hb_tend⟩⟩

/-- Between any two positive left-c.e. reals $\alpha, \beta > 0$, there exists an
$\mathbb{R}$-translation function from $\beta$ to $\alpha$. -/
theorem exists_rTranslationFun_of_leftce_pos {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hlα : IsLeftComputableReal α) (hlβ : IsLeftComputableReal β) :
    ∃ f : ℝ → ℝ, IsRTranslationFun f β α := by
  obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlα
  obtain ⟨bRaw, hbRaw_comp, hbRaw_strict, hbRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlβ
  obtain ⟨a, ha0, ha_comp, ha_strict, ha_tend, _⟩ :=
    shift_prepend_zero' hα haRaw_comp haRaw_strict haRaw_tend
  obtain ⟨b, hb0, hb_comp, hb_strict, hb_tend, _⟩ :=
    shift_prepend_zero' hβ hbRaw_comp hbRaw_strict hbRaw_tend
  exact ⟨piecewiseLinearApprox a b α, isRTranslationFun_iff.mpr
    ⟨piecewiseLinearApprox_computableOn ha0 hb0 ha_comp hb_comp
        ha_strict hb_strict ha_tend hb_tend,
      fun _ hx ↦ piecewiseLinearApprox_bounds ha0 hb0 ha_strict hb_strict ha_tend hb_tend hx,
      piecewiseLinearApprox_tendsto hb0 ha_strict hb_strict ha_tend hb_tend⟩⟩

/-- Between any two left-c.e. reals $\alpha, \beta \in (0, 1]$, there exist an
$\mathbb{R}$-translation function $f$ from $\beta$ to $\alpha$ and a $\mathbb{Q}$-translation
function $g$ from $\beta$ to $\alpha$ such that $g$ agrees with $f$ on $\mathrm{LC}(\beta)$. -/
theorem exists_rTranslationFun_of_leftce {α β : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hlα : IsLeftComputableReal α) (hlβ : IsLeftComputableReal β) :
    ∃ (f : ℝ → ℝ) (g : ℚ →. ℚ), IsRTranslationFun f β α ∧ IsQTranslationFun g β α ∧
      ∀ q ∈ leftCut β, (g q).map (Rat.cast : ℚ → ℝ) = Part.some (f (q : ℝ)) := by
  obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlα
  obtain ⟨bRaw, hbRaw_comp, hbRaw_strict, hbRaw_tend⟩ :=
    isLeftComputableReal_iff_strictMono.mp hlβ
  obtain ⟨a, ha0, ha_comp, ha_strict, ha_tend, _⟩ :=
    shift_prepend_zero' hα.1 haRaw_comp haRaw_strict haRaw_tend
  obtain ⟨b, hb0, hb_comp, hb_strict, hb_tend, hb_lt⟩ :=
    shift_prepend_zero' hβ.1 hbRaw_comp hbRaw_strict hbRaw_tend
  have hf_trans : IsRTranslationFun (piecewiseLinearApprox a b α) β α :=
    isRTranslationFun_iff.mpr
      ⟨piecewiseLinearApprox_computableOn ha0 hb0 ha_comp hb_comp
          ha_strict hb_strict ha_tend hb_tend,
        fun _ hx ↦ piecewiseLinearApprox_bounds ha0 hb0 ha_strict hb_strict ha_tend hb_tend hx,
        piecewiseLinearApprox_tendsto hb0 ha_strict hb_strict ha_tend hb_tend⟩
  let idxPart : ℚ →. ℕ := fun q ↦ Nat.rfind fun N : ℕ ↦ Part.some (decide (q < b (N + 1)))
  let gRaw : ℚ →. ℚ := fun q ↦ (idxPart q).map fun N ↦ evalSegRat a b N q
  let restrictQ : (ℚ →. ℚ) → ℚ →. ℚ := fun h q ↦ if 0 ≤ q ∧ q < 1 then h q else Part.none
  have hrestrict_part : ∀ {h : ℚ →. ℚ}, Partrec h → Partrec (restrictQ h) := by
    intro h hh
    let gateOpt : ℚ → Option ℚ := fun q ↦
      bif decide (0 ≤ q) && decide (q < 1) then some q else none
    have hgate : Partrec fun q : ℚ ↦ (gateOpt q : Part ℚ) :=
      Computable.ofOption (Computable.cond
        (Primrec.and.to_comp.comp (computable_ratLe_bool.comp (Computable.const 0) Computable.id)
          (computable_ratLt_bool.comp Computable.id (Computable.const 1)))
        (Computable.option_some.comp Computable.id) (Computable.const none))
    refine (hgate.bind (hh.comp Computable.snd).to₂).of_eq fun q ↦ ?_
    ext r; dsimp only [restrictQ]; rw [Part.mem_bind_iff]
    by_cases hq : 0 ≤ q ∧ q < 1 <;> simp [gateOpt, hq]
  have hidx_part : Partrec idxPart := Partrec.rfind
    (computable_ratLt_bool.comp Computable.fst
      (hb_comp.comp (Computable.succ.comp Computable.snd))).partrec
  have hg_part : Partrec (restrictQ gRaw) :=
    hrestrict_part (hidx_part.map ((computable_evalSegRat ha_comp hb_comp).comp
      Computable.snd Computable.fst).to₂)
  have hmem_rfind : ∀ {p : ℕ → Bool} {n : ℕ},
      n ∈ Nat.rfind (fun k ↦ Part.some (p k)) ↔ p n = true ∧ ∀ m < n, p m = false :=
    fun {p n} ↦ by
      rw [Nat.mem_rfind (p := fun k ↦ Part.some (p k))]; simp only [Part.mem_some_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun m hm ↦ (h2 hm).symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun {m} hm ↦ (h2 m hm).symm⟩⟩
  have hmem_g : ∀ {q r : ℚ}, r ∈ restrictQ gRaw q ↔
      0 ≤ q ∧ q < 1 ∧ ∃ N : ℕ, q < b (N + 1) ∧ (∀ k < N, b (k + 1) ≤ q) ∧
        r = evalSegRat a b N q := by
    intro q r
    have hr_iff : r ∈ restrictQ gRaw q ↔ (0 ≤ q ∧ q < 1) ∧ r ∈ gRaw q := by
      dsimp only [restrictQ]; split_ifs with h <;> simp [h]
    rw [hr_iff]; dsimp only [gRaw, idxPart]; rw [Part.mem_map_iff]
    simp only [hmem_rfind, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨fun ⟨⟨hq0, hq1⟩, N, ⟨h1, h2⟩, hEq⟩ ↦ ⟨hq0, hq1, N, h1, h2, hEq.symm⟩,
      fun ⟨hq0, hq1, N, h1, h2, hEq⟩ ↦ ⟨⟨hq0, hq1⟩, N, ⟨h1, h2⟩, hEq.symm⟩⟩
  have hq_seg : ∀ {q : ℚ}, q ∈ leftCut β → ∃ N : ℕ, q < b (N + 1) ∧
      (∀ k < N, b (k + 1) ≤ q) ∧ b N ≤ q ∧
      evalSegRat a b N q = a N + (q - b N) / (b (N + 1) - b N) * (a (N + 1) - a N) := by
    intro q hq
    obtain ⟨M, hM⟩ := (hb_tend.eventually (lt_mem_nhds hq.2)).exists
    have hltM : q < b (M + 1) := (Rat.cast_lt.mp hM).trans (hb_strict (Nat.lt_succ_self M))
    have hex : ∃ N : ℕ, N ∈ Nat.rfind fun k : ℕ ↦ Part.some (decide (q < b (k + 1))) := by
      classical
      have hex' : ∃ k : ℕ, q < b (k + 1) := ⟨M, hltM⟩
      exact ⟨Nat.find hex', hmem_rfind.mpr ⟨decide_eq_true (Nat.find_spec hex'),
        fun m hm ↦ decide_eq_false (Nat.find_min hex' hm)⟩⟩
    obtain ⟨N, hN⟩ := hex
    rw [hmem_rfind] at hN; simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hN
    have hbN : b N ≤ q := by
      cases N with
      | zero => rw [hb0]; exact hq.1
      | succ k => exact hN.2 k (Nat.lt_succ_self k)
    exact ⟨N, hN.1, hN.2, hbN, evalSegRat_eq hb_strict le_rfl hbN hN.1⟩
  have hg_agree : ∀ q ∈ leftCut β, (restrictQ gRaw q).map (Rat.cast : ℚ → ℝ) =
      Part.some (piecewiseLinearApprox a b α (q : ℝ)) := by
    intro q hq
    obtain ⟨N, hlt, hprev, hbN, heval⟩ := hq_seg hq
    have hq1 : q < 1 := Rat.cast_lt.mp (by simpa using hq.2.trans_le hβ.2)
    have hmem : evalSegRat a b N q ∈ restrictQ gRaw q :=
      hmem_g.mpr ⟨hq.1, hq1, N, hlt, hprev, rfl⟩
    rw [Part.eq_some_iff.mpr hmem, Part.map_some, heval,
      piecewiseLinearApprox_eq_seg hb_strict (Rat.cast_le.mpr hbN) (Rat.cast_lt.mpr hlt)]
    push_cast; rfl
  refine ⟨piecewiseLinearApprox a b α, restrictQ gRaw, hf_trans, ⟨hg_part, ?_, ?_, ?_⟩, hg_agree⟩
  · intro q r hr; rw [hmem_g] at hr; obtain ⟨hq0, hq1, N, hlt, hprev, rfl⟩ := hr
    have hq_cut : q ∈ leftCut β := ⟨hq0, (Rat.cast_lt.mpr hlt).trans (hb_lt (N + 1))⟩
    obtain ⟨N', hlt', hprev', hbN', heval'⟩ := hq_seg hq_cut
    have hNeq : N = N' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : b (N + 1) ≤ q := hprev' N h1; linarith
      · have hle : b (N' + 1) ≤ q := hprev N' h2; linarith
    subst hNeq
    have hf_bnd := hf_trans.mapsTo ⟨Rat.cast_nonneg.mpr hq0,
      (Rat.cast_lt.mpr hlt).trans (hb_lt (N + 1))⟩
    have hcast : (evalSegRat a b N q : ℝ) = piecewiseLinearApprox a b α (q : ℝ) := by
      rw [heval', piecewiseLinearApprox_eq_seg hb_strict (Rat.cast_le.mpr hbN')
        (Rat.cast_lt.mpr hlt')]
      push_cast; rfl
    exact ⟨hq0, hq1, Rat.cast_nonneg.mp (hcast ▸ hf_bnd.1),
      Rat.cast_lt.mp (by simpa using (hcast ▸ hf_bnd.2).trans_le hα.2)⟩
  · intro q hq
    obtain ⟨N, hlt, hprev, hbN, heval⟩ := hq_seg hq
    have hq1 : q < 1 := Rat.cast_lt.mp (by simpa using hq.2.trans_le hβ.2)
    have hcast : (evalSegRat a b N q : ℝ) = piecewiseLinearApprox a b α (q : ℝ) := by
      rw [heval, piecewiseLinearApprox_eq_seg hb_strict
        (Rat.cast_le.mpr hbN) (Rat.cast_lt.mpr hlt)]
      push_cast; rfl
    exact ⟨evalSegRat a b N q, hmem_g.mpr ⟨hq.1, hq1, N, hlt, hprev, rfl⟩,
      hcast ▸ (hf_trans.mapsTo ⟨Rat.cast_nonneg.mpr hq.1, hq.2⟩).2⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    have htend := Metric.tendsto_nhds.mp hf_trans.tendsto ε hε
    refine Filter.eventually_comap.mpr ((htend.and (ioo_mem_nhdsWithin_Iio hβ.1)).mono ?_)
    rintro x ⟨hdist, hlo, hhi⟩ q rfl
    have hag := hg_agree q ⟨Rat.cast_nonneg.mp hlo.le, hhi⟩
    have hmem : piecewiseLinearApprox a b α (q : ℝ) ∈
        (restrictQ gRaw q).map (Rat.cast : ℚ → ℝ) := hag ▸ Part.mem_some _
    rw [Part.mem_map_iff] at hmem; obtain ⟨r, hr, hrcast⟩ := hmem
    rw [evalOrZero_of_mem hr, hrcast]; exact hdist

/-- Boundary counterexample at $0 \in [0, 1)$: for the left-c.e. reals $0, 1/2 \in [0, 1)$,
neither an $\mathbb{R}$-translation function from $1/2$ to $0$ nor a $\mathbb{Q}$-translation
function from $0$ to $1/2$ exists. -/
theorem counterexample_exists_rTranslationFun_at_zero :
    (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      IsLeftComputableReal 0 ∧ IsLeftComputableReal (1 / 2) ∧
      ¬ (∃ f : ℝ → ℝ, IsRTranslationFun f (1 / 2) 0) ∧
      ¬ (∃ g : ℚ →. ℚ, IsQTranslationFun g 0 (1 / 2)) := by
  refine ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩,
    by simpa using isLeftComputableReal_ratCast 0,
    by simpa using isLeftComputableReal_ratCast (1 / 2), ?_, ?_⟩
  · rintro ⟨f, hf⟩; have h := hf.mapsTo ⟨le_rfl, by norm_num⟩; linarith [h.1, h.2]
  · rintro ⟨g, hg⟩; have h := hg.eq_zero_of_nonpos le_rfl; norm_num at h

end PiecewiseLinear

end Papers.arxiv_2410_15563
