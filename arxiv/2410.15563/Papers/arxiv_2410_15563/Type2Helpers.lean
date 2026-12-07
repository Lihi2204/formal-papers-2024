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

public import Papers.arxiv_2410_15563.PiecewiseLinear
public import Papers.arxiv_2410_15563.RDefs

import TauCeti.Computability.SingleOracle.Primrec

/-!
# Type-2 Oracle Machine and Fuel-Bounded Approximation Helpers

This helper module provides shared Type-2 oracle code compilers and fuel-bounded rational
approximation helpers used across `Monotonization.lean`, `RealTranslation.lean`,
`RandomnessClosure.lean`, and Section 3 for Ivan Titov's paper *Variants of Solovay reducibility*
(`arXiv:2410.15563v3`) under standard Lean axioms:

- **Universal option-step oracle compiler**: `exists_code_of_computable_option_universal`.
- **Fuel-bounded Type-2 prefix evaluation**: `exists_evaln_of_type2ComputesOn`,
  `exists_effectiveApprox_of_real`, `approxAtFuel`, `approxAtFuel_def`, `computable_approxAtFuel`,
  `approxAtFuel_halts`, and `exists_approxAtFuel`.

## Main declarations

- `Papers.arxiv_2410_15563.exists_code_of_computable_option_universal`,
  `Papers.arxiv_2410_15563.exists_evaln_of_type2ComputesOn`,
  `Papers.arxiv_2410_15563.exists_effectiveApprox_of_real`,
  `Papers.arxiv_2410_15563.approxAtFuel`,
  `Papers.arxiv_2410_15563.approxAtFuel_def`,
  `Papers.arxiv_2410_15563.computable_approxAtFuel`,
  `Papers.arxiv_2410_15563.approxAtFuel_halts`,
  `Papers.arxiv_2410_15563.exists_approxAtFuel`.

## Source correspondence

- Supporting computational machinery for `Artikel.tex`
  (`arXiv:2410.15563v3`, Sections 1.4, 2, and 3).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open TauCeti.Oracle.Single Computability

private lemma eval_comp_eq_some_part {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hg : Code.eval O cg x = Part.some y) (hf : Code.eval O cf y = Part.some z) :
    Code.eval O (Code.comp cf cg) x = Part.some z := by
  rw [Code.eval_comp]; exact Part.bind_eq_some_iff.mpr ⟨y, hg, hf⟩

private lemma eval_pair_eq_some_part {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hf : Code.eval O cf x = Part.some y) (hg : Code.eval O cg x = Part.some z) :
    Code.eval O (Code.pair cf cg) x = Part.some (Nat.pair y z) :=
  Part.eq_some_iff.mpr (Code.mem_eval_pair.mpr ⟨y, Part.eq_some_iff.mp hf, z,
    Part.eq_some_iff.mp hg, rfl⟩)

private lemma exists_code_of_computable_part {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ O x, Code.eval O c x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun O x ↦ by rw [hc O]; rfl⟩

private lemma exists_code_ratPrefix_part :
    ∃ c : Code, ∀ (p : ℕ → ℚ) (a k : ℕ),
      Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) c (Nat.pair a k) =
        Part.some (encRatList ((List.range k).map p)) := by
  obtain ⟨c0, hc0⟩ := exists_code_of_computable_part (Computable.const (encRatList []))
  obtain ⟨cs, hcs⟩ := exists_code_of_computable_part (computable_encRatList.comp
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
    have hr0 : Code.eval O Code.right (Nat.pair a (Nat.pair k lk)) = Part.some (Nat.pair k lk) := by
      simpa only [Nat.unpair_pair] using Code.eval_right (O := O) (Nat.pair a (Nat.pair k lk))
    have hr1 : Code.eval O Code.right (Nat.pair k lk) = Part.some lk := by
      simpa only [Nat.unpair_pair] using Code.eval_right (O := O) (Nat.pair k lk)
    have hl1 : Code.eval O Code.left (Nat.pair k lk) = Part.some k := by
      simpa only [Nat.unpair_pair] using Code.eval_left (O := O) (Nat.pair k lk)
    have h1 := eval_comp_eq_some_part hr0 hr1
    have horc : Code.eval O Code.oracle k = Part.some (Encodable.encode (p k)) := by simp [O]
    have h2 := eval_comp_eq_some_part (eval_comp_eq_some_part hr0 hl1) horc
    refine eval_comp_eq_some_part (eval_pair_eq_some_part h1 h2) ?_
    rw [hcs, List.range_succ, List.map_append, List.map_singleton]
    simp only [lk, Nat.unpair_pair, decRatList_encRatList, decodeRatStd_encode]

/-- Compiles a computable bounded-prefix step `step : List ℚ → ℕ → Option ℚ` into a single-oracle
program `M` that halts on `p` satisfying `P` and whose halting outputs on arbitrary oracles are
sound witnesses for `step`. -/
theorem exists_code_of_computable_option_universal {P : (ℕ → ℚ) → Prop}
    {step : List ℚ → ℕ → Option ℚ} (hstep : Computable₂ step)
    (hdom : ∀ ⦃p : ℕ → ℚ⦄, P p → ∀ n : ℕ, ∃ k : ℕ, (step ((List.range k).map p) n).isSome) :
    ∃ M : TauCeti.Oracle.Single.Code,
      (∀ ⦃p : ℕ → ℚ⦄, P p → ∀ n : ℕ,
        ∃ r : ℚ, Encodable.encode r ∈ M.eval (Computability.encodeRatOracle p) n ∧
          ∃ k : ℕ, step ((List.range k).map p) n = some r) ∧
      (∀ (p : ℕ → ℚ) (n : ℕ) (r : ℚ),
        Encodable.encode r ∈ M.eval (Computability.encodeRatOracle p) n →
          ∃ k : ℕ, step ((List.range k).map p) n = some r) := by
  obtain ⟨cpref, hcpref⟩ := exists_code_ratPrefix_part
  have hstepU : Computable fun z : ℕ ↦ step (decRatList z.unpair.2) z.unpair.1 :=
    hstep.comp (computable_decRatList.comp (Computable.snd.comp Computable.unpair))
      (Computable.fst.comp Computable.unpair)
  obtain ⟨ctest, hctest⟩ := exists_code_of_computable_part
    (Computable.cond (Primrec.option_isSome.to_comp.comp hstepU)
      (Computable.const (0 : ℕ)) (Computable.const 1))
  obtain ⟨cout, hcout⟩ := exists_code_of_computable_part (computable_encodeRat_std.comp
    (Computable.option_getD hstepU (Computable.const (0 : ℚ))))
  let idCode : Code := Code.pair Code.left Code.right
  let t : Code := Code.comp ctest (Code.pair Code.left cpref)
  let kSearch : Code := Code.comp (Code.rfind' t) (Code.pair idCode Code.zero)
  let M : Code := Code.comp cout (Code.pair idCode (Code.comp cpref (Code.pair idCode kSearch)))
  have hid : ∀ (p : ℕ → ℚ) (n : ℕ),
      Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) idCode n = Part.some n := fun p n ↦ by
    simpa only [Nat.pair_unpair] using
      eval_pair_eq_some_part (Code.eval_left (O := (Computability.encodeRatOracle p : ℕ →. ℕ)) n)
        (Code.eval_right n)
  have ht : ∀ (p : ℕ → ℚ) (n k : ℕ),
      Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) t (Nat.pair n k) =
        Part.some (bif (step ((List.range k).map p) n).isSome then 0 else 1) := fun p n k ↦ by
    let O : ℕ →. ℕ := Computability.encodeRatOracle p
    have hl : Code.eval O Code.left (Nat.pair n k) = Part.some n := by
      simpa only [Nat.unpair_pair] using Code.eval_left (O := O) (Nat.pair n k)
    refine eval_comp_eq_some_part (eval_pair_eq_some_part hl (hcpref p n k)) ?_
    rw [hctest]; simp only [Nat.unpair_pair, decRatList_encRatList]
  refine ⟨M, fun p hp n ↦ ?_, fun p n r hr ↦ ?_⟩
  · let O : ℕ →. ℕ := Computability.encodeRatOracle p
    let k₀ := Nat.find (hdom hp n)
    have hk₀_spec : (step ((List.range k₀).map p) n).isSome = true := Nat.find_spec (hdom hp n)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hk₀_spec
    have hkSearch : Code.eval O kSearch n = Part.some k₀ := by
      refine eval_comp_eq_some_part (eval_pair_eq_some_part (hid p n) (Code.eval_zero n))
        (Part.eq_some_iff.mpr ?_)
      rw [Code.eval_rfind', Part.mem_map_iff]
      refine ⟨k₀, Nat.mem_rfind.mpr ⟨?_, fun {i} hi ↦ ?_⟩, Nat.add_zero k₀⟩
      · have ht0 : Code.eval O t (Nat.pair n k₀) = Part.some 0 := by
          change Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) t (Nat.pair n k₀) = _
          rw [ht, hk₀_spec]; rfl
        rw [Nat.add_zero, ht0]
        exact Part.mem_map _ (Part.mem_some 0)
      · have hfalse : (step ((List.range i).map p) n).isSome = false :=
          Bool.eq_false_iff.mpr (Nat.find_min (hdom hp n) hi)
        have hti : Code.eval O t (Nat.pair n i) = Part.some 1 := by
          change Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) t (Nat.pair n i) = _
          rw [ht, hfalse]; rfl
        rw [Nat.add_zero, hti]
        exact Part.mem_map _ (Part.mem_some 1)
    have hpref_k₀ := eval_comp_eq_some_part (eval_pair_eq_some_part (hid p n) hkSearch)
      (hcpref p n k₀)
    refine ⟨r, Part.eq_some_iff.mp ?_, k₀, hr⟩
    refine eval_comp_eq_some_part (eval_pair_eq_some_part (hid p n) hpref_k₀) ?_
    rw [hcout]; simp only [Nat.unpair_pair, decRatList_encRatList, hr, Option.getD_some]
  · let O : ℕ →. ℕ := Computability.encodeRatOracle p
    have hM : M = Code.comp cout (Code.pair idCode (Code.comp cpref (Code.pair idCode kSearch))) :=
      rfl
    have hr' : Encodable.encode r ∈
        Part.bind (Code.eval O (Code.pair idCode (Code.comp cpref (Code.pair idCode kSearch))) n)
          (Code.eval O cout) := by
      have hr0 : Encodable.encode r ∈ Code.eval O M n := hr
      rw [hM, Code.eval_comp] at hr0
      exact hr0
    obtain ⟨u, hu, hcout_mem⟩ := Part.mem_bind_iff.mp hr'
    rw [Code.mem_eval_pair] at hu
    obtain ⟨n', hn', a, ha, rfl⟩ := hu
    rw [hid p n, Part.mem_some_iff] at hn'
    cases hn'
    have ha' : a ∈ Part.bind (Code.eval O (Code.pair idCode kSearch) n) (Code.eval O cpref) := by
      have ha0 : a ∈ Code.eval O (Code.comp cpref (Code.pair idCode kSearch)) n := ha
      rw [Code.eval_comp] at ha0
      exact ha0
    obtain ⟨v, hv, ha_mem⟩ := Part.mem_bind_iff.mp ha'
    rw [Code.mem_eval_pair] at hv
    obtain ⟨n'', hn'', k₀, hk₀, rfl⟩ := hv
    rw [hid p n, Part.mem_some_iff] at hn''
    cases hn''
    rw [hcpref p n k₀, Part.mem_some_iff] at ha_mem
    cases ha_mem
    have hk₀' : k₀ ∈ Part.bind (Code.eval O (Code.pair idCode Code.zero) n)
        (Code.eval O (Code.rfind' t)) := by
      have hk0 : k₀ ∈ Code.eval O kSearch n := hk₀
      change k₀ ∈ Code.eval O (Code.comp (Code.rfind' t) (Code.pair idCode Code.zero)) n at hk0
      rw [Code.eval_comp] at hk0
      exact hk0
    obtain ⟨w, hw, hk₀_rfind⟩ := Part.mem_bind_iff.mp hk₀'
    rw [eval_pair_eq_some_part (hid p n) (Code.eval_zero n), Part.mem_some_iff] at hw
    rw [hw, Code.eval_rfind', Part.mem_map_iff] at hk₀_rfind
    obtain ⟨m, hm_rfind, hm_add⟩ := hk₀_rfind
    simp only [Nat.add_zero] at hm_rfind hm_add
    obtain rfl : m = k₀ := hm_add
    obtain ⟨b0, hb0_mem, hb0_eq⟩ := (Part.mem_map_iff _).mp (Nat.rfind_spec hm_rfind)
    obtain rfl : b0 = 0 := decide_eq_true_eq.mp hb0_eq
    rw [ht p n m, Part.mem_some_iff] at hb0_mem
    have hsome : (step ((List.range m).map p) n).isSome = true := by
      cases hs : (step ((List.range m).map p) n).isSome
      · rw [hs] at hb0_mem; contradiction
      · rfl
    obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hsome
    rw [hcout, Part.mem_some_iff] at hcout_mem
    simp only [Nat.unpair_pair, decRatList_encRatList, hr₀, Option.getD_some] at hcout_mem
    cases Encodable.encode_injective hcout_mem
    exact ⟨m, hr₀⟩

/-- Checks whether bounded-fuel evaluation of `M` on rational oracle prefix `w` at query `i`
halts with a canonical rational encoding output. -/
def checkCanonicalRatOut (M : Code) (w : List ℚ) (i : ℕ) : Bool :=
  Option.casesOn (Code.evaln (fun z ↦ (w[z]?).map Encodable.encode) w.length M i) false
    fun d ↦ decide (Encodable.encode (decodeRatStd d.output) ≤ d.output) &&
      decide (d.output ≤ Encodable.encode (decodeRatStd d.output))

/-- Checks whether `checkCanonicalRatOut M w i` succeeds for every query index `i < k`. -/
def checkCanonicalRatPrefix (M : Code) (w : List ℚ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkCanonicalRatPrefix M w k && checkCanonicalRatOut M w k

/-- Characterization of `checkCanonicalRatPrefix M w k = true`. -/
lemma checkCanonicalRatPrefix_eq_true_iff (M : Code) (w : List ℚ) (k : ℕ) :
    checkCanonicalRatPrefix M w k = true ↔
      ∀ i < k, ∃ d : Code.Halt,
        Code.evaln (fun z ↦ (w[z]?).map Encodable.encode) w.length M i = some d ∧
        Encodable.encode (decodeRatStd d.output) = d.output := by
  induction k with
  | zero => simp [checkCanonicalRatPrefix]
  | succ n ih =>
    rw [checkCanonicalRatPrefix, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlast⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact hn i hlt
      · dsimp only [checkCanonicalRatOut] at hlast
        cases hev : Code.evaln (fun z ↦ (w[z]?).map Encodable.encode) w.length M i with
        | none => rw [hev] at hlast; simp at hlast
        | some d =>
          rw [hev] at hlast
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hlast
          exact ⟨d, rfl, Nat.le_antisymm (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)⟩
    · intro hall
      refine ⟨fun i hi ↦ hall i (Nat.lt_succ_of_lt hi), ?_⟩
      obtain ⟨d, hd, henc⟩ := hall n (Nat.lt_succ_self n)
      dsimp only [checkCanonicalRatOut]
      rw [hd, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨henc.le, henc.ge⟩

/-- Computability of `checkCanonicalRatPrefix M`. -/
lemma computable_checkCanonicalRatPrefix (M : Code) :
    Computable₂ (checkCanonicalRatPrefix M) := by
  have horc : Computable fun p : List ℚ × ℕ ↦ p.1.map Encodable.encode :=
    Computable.list_map Computable.fst (computable_encodeRat_std.comp Computable.snd)
  have hev : Computable fun p : List ℚ × ℕ ↦
      Code.evaln (fun z ↦ (p.1.map Encodable.encode)[z]?) p.1.length M p.2 :=
    Code.primrec_evaln_list.to_comp.comp
      (horc.pair ((Computable.list_length.comp Computable.fst).pair
        ((Computable.const M).pair Computable.snd)))
  let eqNatBool : (List ℚ × ℕ) × Code.Halt → Bool := fun p ↦
    decide (Encodable.encode (decodeRatStd p.2.output) ≤ p.2.output) &&
      decide (p.2.output ≤ Encodable.encode (decodeRatStd p.2.output))
  have hencOut : Computable fun p : (List ℚ × ℕ) × Code.Halt ↦
      Encodable.encode (decodeRatStd p.2.output) :=
    computable_encodeRat_std.comp (computable_decodeRatStd.comp
      (Code.Halt.primrec_output.to_comp.comp Computable.snd))
  have houtVal : Computable fun p : (List ℚ × ℕ) × Code.Halt ↦ p.2.output :=
    Code.Halt.primrec_output.to_comp.comp Computable.snd
  have heqNatBool : Computable eqNatBool :=
    Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp hencOut houtVal)
      (Primrec.nat_le.decide.to_comp.comp houtVal hencOut)
  have hout : Computable₂ (checkCanonicalRatOut M) := by
    have hcomp := Computable.option_casesOn hev (Computable.const false) heqNatBool.to₂
    refine Computable₂.mk <| hcomp.of_eq fun ⟨w, i⟩ ↦ ?_
    have horc_eq : (fun z ↦ (w.map Encodable.encode)[z]?) =
        (fun z ↦ (w[z]?).map Encodable.encode) := funext fun z ↦ List.getElem?_map
    dsimp only [Function.comp_apply, checkCanonicalRatOut, eqNatBool]
    rw [horc_eq]
  let recStep : (List ℚ × ℕ) → ℕ × Bool → Bool :=
    fun wk kb ↦ kb.2 && checkCanonicalRatOut M wk.1 kb.1
  have hrecStep : Computable₂ recStep :=
    Computable₂.mk <| Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hout.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const true) hrecStep
  refine Computable₂.mk <| hrec.of_eq fun ⟨w, k⟩ ↦ ?_
  induction k with
  | zero => rfl
  | succ n ih => exact congrArg (· && _) ih

/-- Extracts a finite fuel bound `k` and effective output prefix `qs` for `Type2ComputesOn` on an
effective approximation `p` converging to `x ∈ X`. -/
theorem exists_evaln_of_type2ComputesOn {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ}
    (hM : Type2ComputesOn M f X) {x : ℝ} (hx : x ∈ X) {p : ℕ → ℚ}
    (hp : IsEffectiveApprox p) (htend : Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop (𝓝 x))
    (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      ∃ qs : List ℚ, evalPrefixQ M ((List.range k).map p) m = some qs ∧
        isEffPrefixBool qs = true ∧
        checkCanonicalRatPrefix M ((List.range k).map p) (m + 1) = true ∧
        |f x - (qs.getD m 0 : ℝ)| < (2 : ℝ) ^ (-((m : ℤ) - 1)) := by
  obtain ⟨qSeq, hqeff, hqtend, hqmem⟩ := (type2ComputesOn_iff.mp hM) hx hp htend
  have hex : ∃ k : ℕ, ∀ i ≤ m, ∃ d : Code.Halt,
      Code.evaln (fun z ↦ (((List.range k).map p)[z]?).map Encodable.encode) k M i =
        some d ∧ d.output = Encodable.encode (qSeq i) := by
    have hiff : ∀ i y : ℕ, y ∈ M.eval (Computability.encodeRatOracle p) i ↔
        ∃ k d, Code.evaln (fun z ↦ (((List.range k).map p)[z]?).map Encodable.encode)
          k M i = some d ∧ d.output = y := fun i y ↦ by
      rw [Code.mem_eval_iff_exists_evaln_range_map]
      refine exists₂_congr fun k d ↦ ?_
      have horc : (fun z ↦ ((List.range k).map (Computability.encodeRatOracle p))[z]?) =
          (fun z ↦ (((List.range k).map p)[z]?).map Encodable.encode) := funext fun z ↦ by
        rw [List.getElem?_map, List.getElem?_map, Option.map_map,
          Computability.encodeRatOracle_def p]
        rfl
      rw [horc]
    induction m with
    | zero =>
      obtain ⟨k, d, hk, hd⟩ := (hiff 0 _).mp (hqmem 0)
      exact ⟨k, fun i hi ↦ by
        have hi0 : i = 0 := Nat.le_zero.mp hi
        rw [hi0]
        exact ⟨d, hk, hd⟩⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨kn, dn, hkn, hdn⟩ := (hiff (n + 1) _).mp (hqmem (n + 1))
      refine ⟨max k kn, fun i hi ↦ ?_⟩
      have hmono_rng : ∀ {k₁ k₂ : ℕ} {d : Code.Halt} {i : ℕ}, k₁ ≤ k₂ →
          Code.evaln (fun z ↦ (((List.range k₁).map p)[z]?).map Encodable.encode)
            k₁ M i = some d →
          Code.evaln (fun z ↦ (((List.range k₂).map p)[z]?).map Encodable.encode)
            k₂ M i = some d := by
        intro k₁ k₂ d i hk12 hd1
        have huse1 : d.use ≤ k₁ := Code.evaln_use_le hd1
        refine Code.evaln_mono hk12 (Code.evaln_eq_some_of_eqOn hd1 fun z hz ↦ ?_)
        have hz1 : z < k₁ := lt_of_lt_of_le hz huse1
        have hz2 : z < k₂ := lt_of_lt_of_le hz1 hk12
        have hl1 : z < ((List.range k₁).map p).length := by simp [hz1]
        have hl2 : z < ((List.range k₂).map p).length := by simp [hz2]
        rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
        simp
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact ⟨dn, hmono_rng (le_max_right _ _) hkn, hdn⟩
      · obtain ⟨d, hd, hdo⟩ := hk i (Nat.lt_succ_iff.mp hlt)
        exact ⟨d, hmono_rng (le_max_left _ _) hd, hdo⟩
  obtain ⟨k₀, hk₀⟩ := hex
  let k := k₀ + 1
  let qs : List ℚ := (List.range (m + 1)).map qSeq
  have hk_step : ∀ i ≤ m, ∃ d : Code.Halt,
      Code.evaln (fun z ↦ (((List.range k).map p)[z]?).map Encodable.encode)
        ((List.range k).map p).length M i = some d ∧ d.output = Encodable.encode (qSeq i) := by
    intro i hi
    obtain ⟨d, hd, hdo⟩ := hk₀ i hi
    have huse : d.use ≤ k₀ := Code.evaln_use_le hd
    have hd' := Code.evaln_eq_some_of_eqOn
      (τ := fun z ↦ (((List.range k).map p)[z]?).map Encodable.encode) hd fun z hz ↦ by
      dsimp only
      have hzk0 : z < k₀ := lt_of_lt_of_le hz huse
      have hzk : z < k := Nat.lt_succ_of_lt hzk0
      have hl1 : z < ((List.range k₀).map p).length := by simp [hzk0]
      have hl2 : z < ((List.range k).map p).length := by simp [k, hzk]
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
      simp
    have hd'' := Code.evaln_mono (Nat.le_succ k₀) hd'
    have hlen_eq : ((List.range k).map p).length = k₀ + 1 := by simp [k]
    rw [hlen_eq]
    exact ⟨d, hd'', hdo⟩
  have hev : evalPrefixQ M ((List.range k).map p) m = some qs := by
    refine evalPrefixQ_eq_some_iff.mpr ⟨by simp [qs], fun i hi ↦ ?_⟩
    obtain ⟨d, hd, hdo⟩ := hk_step i hi
    refine ⟨d, hd, ?_⟩
    have him : i < qs.length := by simp [qs]; omega
    rw [List.getElem?_eq_getElem him]
    simp [qs, hdo, decodeRatStd_encode]
  have heff : isEffPrefixBool qs = true := by
    refine (isEffPrefixBool_eq_true_iff qs).mpr ⟨by simp [qs], fun i hi ↦ ?_⟩
    simp only [qs, List.length_map, List.length_range] at hi
    simp only [qs, List.getElem_map, List.getElem_range]
    have hstep := (isEffectiveApprox_iff.mp hqeff) i
    rw [abs_sub_comm] at hstep
    exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hstep)
  have hcan : checkCanonicalRatPrefix M ((List.range k).map p) (m + 1) = true := by
    refine (checkCanonicalRatPrefix_eq_true_iff M ((List.range k).map p) (m + 1)).mpr fun i hi ↦ ?_
    obtain ⟨d, hd, hdo⟩ := hk_step i (Nat.lt_succ_iff.mp hi)
    exact ⟨d, hd, by rw [hdo, decodeRatStd_encode]⟩
  have hget : qs.getD m 0 = qSeq m := by
    have hm_len : m < qs.length := by simp [qs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len, Option.getD_some]
    simp [qs]
  refine ⟨k, Nat.succ_pos k₀, qs, hev, heff, hcan, ?_⟩
  rw [hget]
  cases m with
  | zero =>
    have h1 := hqeff.abs_sub_succ_lt hqtend 0
    have h0 := (isEffectiveApprox_iff.mp hqeff) 0
    have htri := abs_sub_le (qSeq 0 : ℝ) (qSeq 1 : ℝ) (f x)
    rw [abs_sub_comm (qSeq 1 : ℝ) (f x), abs_sub_comm (qSeq 0 : ℝ) (f x)] at htri
    simp only [CharP.cast_eq_zero, neg_zero, zpow_zero] at h1 h0
    have hexp : (-((↑(0 : ℕ) : ℤ) - 1)) = (1 : ℤ) := by norm_num
    rw [hexp, zpow_one]
    linarith
  | succ n =>
    simpa only [Nat.cast_succ, add_sub_cancel_right] using hqeff.abs_sub_succ_lt hqtend n

/-- Every real number admits an effective rational approximation sequence. -/
theorem exists_effectiveApprox_of_real (z : ℝ) :
    ∃ ψ : ℕ → ℚ, IsEffectiveApprox ψ ∧ Filter.Tendsto (fun k ↦ (ψ k : ℝ)) Filter.atTop (𝓝 z) := by
  let q₀ : ℚ := (⌊2 * z⌋ : ℚ) / 2
  have hle : ⌊2 * z⌋ ≤ (2 * z) := Int.floor_le (2 * z)
  have hlt : 2 * z < (⌊2 * z⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * z)
  have hz : |z - ([q₀][([q₀] : List ℚ).length - 1] : ℝ)| ≤
      (2 : ℝ) ^ (-(([q₀] : List ℚ).length : ℤ)) := by
    simp only [List.length_singleton, Nat.sub_self, List.getElem_singleton, Nat.cast_one]
    push_cast [q₀]
    rw [show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num, abs_le]
    constructor <;> linarith
  obtain ⟨ψ, _, hψ_eff, hψ_tend⟩ := isEffectiveApprox_extend_real
    (by simp : 0 < ([q₀] : List ℚ).length) (fun i hi ↦ by simp at hi) hz
  exact ⟨ψ, hψ_eff, hψ_tend⟩

/-- Evaluates oracle machine `M` on constant oracle `q` at precision index `m + 1` with step fuel
`s`, checking effective-prefix and canonical-encoding validity of the produced prefix. -/
def approxAtFuel (M : TauCeti.Oracle.Single.Code) (q : ℚ) (m s : ℕ) : Option ℚ :=
  let w := (List.range s).map (fun _ ↦ q)
  Option.casesOn (evalPrefixQ M w (m + 1)) none fun qs ↦
    bif isEffPrefixBool qs && checkCanonicalRatPrefix M w (m + 2) then
      some (qs.getD (m + 1) 0)
    else none

/-- Definitional equality for `approxAtFuel`. -/
theorem approxAtFuel_def (M : TauCeti.Oracle.Single.Code) (q : ℚ) (m s : ℕ) :
    approxAtFuel M q m s =
      let w := (List.range s).map (fun _ ↦ q)
      Option.casesOn (evalPrefixQ M w (m + 1)) none fun qs ↦
        bif isEffPrefixBool qs && checkCanonicalRatPrefix M w (m + 2) then
          some (qs.getD (m + 1) 0)
        else none := rfl

/-- Computability of `approxAtFuel M` in `(q, m, s)`. -/
theorem computable_approxAtFuel (M : TauCeti.Oracle.Single.Code) :
    Computable fun p : (ℚ × ℕ) × ℕ ↦ approxAtFuel M p.1.1 p.1.2 p.2 := by
  have hrep : Computable fun p : (ℚ × ℕ) × ℕ ↦ (List.range p.2).map (fun _ ↦ p.1.1) :=
    Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hev : Computable fun p : (ℚ × ℕ) × ℕ ↦
      evalPrefixQ M ((List.range p.2).map (fun _ ↦ p.1.1)) (p.1.2 + 1) :=
    (computable_evalPrefixQ M).comp hrep
      (Computable.succ.comp (Computable.snd.comp Computable.fst))
  have hcan : Computable fun p : (ℚ × ℕ) × ℕ ↦
      checkCanonicalRatPrefix M ((List.range p.2).map (fun _ ↦ p.1.1)) (p.1.2 + 2) :=
    (computable_checkCanonicalRatPrefix M).comp hrep
      (Computable.succ.comp (Computable.succ.comp (Computable.snd.comp Computable.fst)))
  exact Computable.option_casesOn hev (Computable.const (none : Option ℚ))
    (Computable.cond
      (Primrec.and.to_comp.comp (computable_isEffPrefixBool.comp Computable.snd)
        (hcan.comp Computable.fst))
      (Primrec.option_some.to_comp.comp ((Primrec.list_getD (0 : ℚ)).to_comp.comp
        Computable.snd
        (Computable.succ.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))))
      (Computable.const none)).to₂

/-- Soundness of `approxAtFuel`: any halting output `r` satisfies `Type2HaltsWithTol`. -/
theorem approxAtFuel_halts {M : TauCeti.Oracle.Single.Code} {q : ℚ} {m s : ℕ} {r : ℚ}
    (h : approxAtFuel M q m s = some r) :
    Type2HaltsWithTol M (fun _ ↦ q) m r := by
  rw [approxAtFuel_def] at h
  dsimp only at h
  cases hev : evalPrefixQ M ((List.range s).map (fun _ ↦ q)) (m + 1) with
  | none => rw [hev] at h; simp at h
  | some qs =>
    rw [hev] at h
    cases hcond : isEffPrefixBool qs &&
        checkCanonicalRatPrefix M ((List.range s).map (fun _ ↦ q)) (m + 2) with
    | false =>
      change (bif isEffPrefixBool qs &&
          checkCanonicalRatPrefix M ((List.range s).map (fun _ ↦ q)) (m + 2) then
        some (qs.getD (m + 1) 0) else none) = some r at h
      rw [hcond] at h
      simp at h
    | true =>
      change (bif isEffPrefixBool qs &&
          checkCanonicalRatPrefix M ((List.range s).map (fun _ ↦ q)) (m + 2) then
        some (qs.getD (m + 1) 0) else none) = some r at h
      rw [hcond] at h
      obtain rfl : qs.getD (m + 1) 0 = r := Option.some.inj (by simpa using h)
      obtain ⟨heff, hcan⟩ := Bool.and_eq_true_iff.mp hcond
      obtain ⟨hlen, hget⟩ := evalPrefixQ_eq_some_iff.mp hev
      obtain ⟨hqslen, hqseff⟩ := (isEffPrefixBool_eq_true_iff qs).mp heff
      have hcan' := (checkCanonicalRatPrefix_eq_true_iff M
        ((List.range s).map (fun _ ↦ q)) (m + 2)).mp hcan
      let qSeq : ℕ → ℚ := fun i ↦ if hi : i < qs.length then qs[i] else qs[qs.length - 1]
      rw [type2HaltsWithTol_iff]
      refine ⟨isEffectiveApprox_const q, qSeq, isEffectiveApprox_of_prefix hqslen hqseff,
        fun i hi ↦ ?_, ?_⟩
      · obtain ⟨d, hd, hqi⟩ := hget i hi
        obtain ⟨d', hd', henc'⟩ := hcan' i (by omega)
        rcases Option.some.inj (hd'.symm.trans hd) with rfl
        have hi_len : i < qs.length := by omega
        have hqseq_eq : qSeq i = decodeRatStd d'.output := by
          simp only [qSeq, hi_len, ↓reduceDIte]
          have hqi' : qs[i]? = some qs[i] := List.getElem?_eq_getElem hi_len
          exact Option.some.inj (hqi'.symm.trans hqi)
        rw [hqseq_eq, henc']
        refine Code.evaln_sound hd fun z hz y hy ↦ ?_
        have hzs : z < s := by
          by_contra hge
          have hnone : ((List.range s).map (fun _ ↦ q))[z]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [hnone] at hy
          simp at hy
        have hlen_s : z < ((List.range s).map (fun _ ↦ q)).length := by simp [hzs]
        rw [List.getElem?_eq_getElem hlen_s, List.getElem_map] at hy
        obtain rfl : Encodable.encode q = y := Option.some.inj hy
        exact Part.mem_some_iff.mpr (Computability.encodeRatOracle_apply (fun _ ↦ q) z).symm
      · have hm1 : m + 1 < qs.length := by omega
        dsimp only [qSeq]
        rw [dite_eq_left hm1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hm1, Option.getD_some]

/-- Completeness of `approxAtFuel` on `(q : ℝ) ∈ X` when `Type2ComputesOn M f X`. -/
theorem exists_approxAtFuel {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ}
    (hM : Type2ComputesOn M f X) {q : ℚ} (hq : (q : ℝ) ∈ X) (m : ℕ) :
    ∃ s : ℕ, ∃ r : ℚ, approxAtFuel M q m s = some r := by
  obtain ⟨s, _, qs, hev, heff, hcan, _⟩ :=
    exists_evaln_of_type2ComputesOn hM hq (isEffectiveApprox_const q) tendsto_const_nhds (m + 1)
  refine ⟨s, qs.getD (m + 1) 0, ?_⟩
  rw [approxAtFuel_def]
  dsimp only
  rw [hev]
  change (bif isEffPrefixBool qs &&
      checkCanonicalRatPrefix M ((List.range s).map (fun _ ↦ q)) (m + 2) then
    some (qs.getD (m + 1) 0) else none) = some _
  rw [heff, hcan]
  rfl

end Papers.arxiv_2410_15563
