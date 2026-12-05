module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import Mathlib.Computability.PartrecCode

/-!
# Acceptable Computable Enumeration and Zero-Stream Compiler on Baire Space

This module constructs the acceptable computable enumeration $(\Phi_e)_{e \in \mathbb{N}}$ of
Type-2 computable partial stream operators on Baire space $\mathbb{N}^\mathbb{N}$, the universal
Type-2 computable operator $\mathsf{U}$, uniform `s-m-n` compilation and Kleene's second recursion
theorem, uniform total zero-stuttering simulation preserving nonzero output range, and the uniform
$\Pi^0_2$ infinitely-many-zeroes stream compiler under standard Lean axioms for Andrews, Lempp,
Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`).

## Main declarations

- `Papers.arxiv_2402_13163.rawStepType2`, `Papers.arxiv_2402_13163.wordMachineType2`,
  `Papers.arxiv_2402_13163.evalType2`, `Papers.arxiv_2402_13163.univType2`.
- `Papers.arxiv_2402_13163.exists_evalType2_eq`,
  `Papers.arxiv_2402_13163.isType2Computable_iff_exists_evalType2`,
  `Papers.arxiv_2402_13163.exists_primrec_index_of_family`,
  `Papers.arxiv_2402_13163.exists_primrec_index_gt_of_family`,
  `Papers.arxiv_2402_13163.exists_fixed_point_evalType2`.
- `Papers.arxiv_2402_13163.stutterZeroStream`,
  `Papers.arxiv_2402_13163.exists_primrec_stutterZero_evalType2`.
- `Papers.arxiv_2402_13163.exists_isType2Computable_frequently_zero_iff`,
  `Papers.arxiv_2402_13163.exists_isType2Computable_dom_evalType2_iff`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Sections 2–5:
  `\label{sec:background}`, $\Pi^0_2$ zero-stream
  reductions, recursion-theorem diagonalizations, total zero-padding simulation for
  $\mathsf{C}_{\mathbb{N}}$ in Section 4 lines 1732–1735, and universal functional $\mathsf{U}$ in
  Section 5 preceding `\label{thm:dis_x_g}` and `\label{thm:dis_join_irreducible}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Computability

section Helpers

private lemma filterMap_range_prefix_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) :
    (List.range L₁).filterMap g₁ <+: (List.range L₂).filterMap g₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.filterMap_append,
    List.filterMap_congr fun i hi ↦ hg i (List.mem_range.mp hi)]
  exact List.prefix_append _ _

private lemma head?_eq_some_of_prefix {β : Type*} {xs ys : List β} (hpre : xs <+: ys) {b : β}
    (hb : xs.head? = some b) : ys.head? = some b := by
  rcases hpre with ⟨zs, rfl⟩
  cases xs with
  | nil => simp at hb
  | cons a xs' => simpa using hb

private lemma head?_filterMap_range_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) {b : β}
    (hb : ((List.range L₁).filterMap g₁).head? = some b) :
    ((List.range L₂).filterMap g₂).head? = some b :=
  head?_eq_some_of_prefix (filterMap_range_prefix_of_le hL hg) hb

private lemma exists_head?_eq_some_of_mem {β : Type*} {xs : List β} {x : β} (hx : x ∈ xs) :
    ∃ b : β, xs.head? = some b := by
  cases xs with | nil => simp at hx | cons a _ => exact ⟨a, rfl⟩

private lemma prefixWord_succ_cons (p : ℕ → ℕ) (n : ℕ) :
    prefixWord p (n + 1) = p 0 :: prefixWord (tailStream p) n := by
  simp only [prefixWord_def, List.ofFn_succ, Fin.val_zero, Fin.val_succ, tailStream_apply]

private lemma prefixWord_prependTag_succ (i : ℕ) (p : ℕ → ℕ) (n : ℕ) :
    prefixWord (prependTag i p) (n + 1) = i :: prefixWord p n := by
  rw [prefixWord_succ_cons, prependTag_zero, tailStream_prependTag]

private lemma take_prefixWord (p : ℕ → ℕ) {n m : ℕ} (hmn : m ≤ n) :
    (prefixWord p n).take m = prefixWord p m := by
  have hpre : prefixWord p m <+: prefixWord p n := prefixWord_isPrefix_iff.mpr hmn
  rw [List.prefix_iff_eq_take] at hpre; simpa using hpre.symm

end Helpers

section EvalType2

/-- Bounded fuel-and-prefix coordinate step function induced by `c : Nat.Partrec.Code`. -/
def rawStepType2 (c : Nat.Partrec.Code) (w : List ℕ) (k : ℕ) : Option ℕ :=
  ((List.range w.length).filterMap fun m ↦
    Nat.Partrec.Code.evaln m.unpair.2 c (Encodable.encode (w.take m.unpair.1, k))).head?

/-- Definitional equality for `rawStepType2`. -/
theorem rawStepType2_def (c : Nat.Partrec.Code) (w : List ℕ) (k : ℕ) :
    rawStepType2 c w k = ((List.range w.length).filterMap fun m ↦
      Nat.Partrec.Code.evaln m.unpair.2 c (Encodable.encode (w.take m.unpair.1, k))).head? := by
  rfl

/-- For every code `c`, `rawStepType2 c` is prefix-consistent on input words. -/
theorem isPrefixConsistent_rawStepType2 (c : Nat.Partrec.Code) :
    IsPrefixConsistent (rawStepType2 c) := by
  rw [isPrefixConsistent_iff]; intro u v huv k b hb
  refine head?_filterMap_range_of_le huv.length_le (fun m hm ↦ ?_) hb
  rcases huv with ⟨t, rfl⟩
  rw [List.take_append_of_le_length ((Nat.unpair_left_le m).trans (le_of_lt hm))]

private lemma primrec_rawStepType2 :
    Primrec fun p : (Nat.Partrec.Code × List ℕ) × ℕ ↦ rawStepType2 p.1.1 p.1.2 p.2 := by
  have hc : Primrec fun q : ((Nat.Partrec.Code × List ℕ) × ℕ) × ℕ ↦ q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec fun q : ((Nat.Partrec.Code × List ℕ) × ℕ) × ℕ ↦ q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hm₁ : Primrec fun q : ((Nat.Partrec.Code × List ℕ) × ℕ) × ℕ ↦ q.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hm₂ : Primrec fun q : ((Nat.Partrec.Code × List ℕ) × ℕ) × ℕ ↦ q.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have henc : Primrec fun q : ((Nat.Partrec.Code × List ℕ) × ℕ) × ℕ ↦
      Encodable.encode (q.1.1.2.take q.2.unpair.1, q.1.2) :=
    Primrec.encode.comp ((Primrec.list_take.comp hm₁ hw).pair (Primrec.snd.comp Primrec.fst))
  have hevaln : Primrec₂ fun (p : (Nat.Partrec.Code × List ℕ) × ℕ) (m : ℕ) ↦
      Nat.Partrec.Code.evaln m.unpair.2 p.1.1 (Encodable.encode (p.1.2.take m.unpair.1, p.2)) :=
    (Nat.Partrec.Code.primrec_evaln.comp ((hm₂.pair hc).pair henc)).to₂
  have hrange : Primrec fun p : (Nat.Partrec.Code × List ℕ) × ℕ ↦ List.range p.1.2.length :=
    Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_head?.comp (Primrec.listFilterMap hrange hevaln)

/-- The `e`-th canonical prefix-monotone word machine `List ℕ → List ℕ`. -/
def wordMachineType2 (e : ℕ) (w : List ℕ) : List ℕ :=
  wordMachineOfStep (rawStepType2 (Denumerable.ofNat Nat.Partrec.Code e)) w

/-- Definitional equality for `wordMachineType2`. -/
theorem wordMachineType2_def (e : ℕ) (w : List ℕ) :
    wordMachineType2 e w =
      wordMachineOfStep (rawStepType2 (Denumerable.ofNat Nat.Partrec.Code e)) w := by rfl

/-- The `e`-th partial computable stream operator $\Phi_e$ on Baire space. -/
noncomputable def evalType2 (e : ℕ) : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineType2 e)

/-- Definitional equality for `evalType2`. -/
theorem evalType2_def (e : ℕ) : evalType2 e = evalWordMachine (wordMachineType2 e) := by rfl

/-- Pointwise evaluation formula for `evalType2`. -/
theorem evalType2_apply (e : ℕ) (p : ℕ → ℕ) :
    evalType2 e p = evalWordMachine (wordMachineType2 e) p := by rfl

/-- Every indexed word machine `wordMachineType2 e` is prefix-monotone. -/
theorem isPrefixMonotone_wordMachineType2 (e : ℕ) : IsPrefixMonotone (wordMachineType2 e) :=
  (isPrefixConsistent_rawStepType2 _).isPrefixMonotone_wordMachineOfStep

/-- Coordinatewise prefix-machine characterization of membership in `evalType2 e p`. -/
theorem mem_evalType2_iff_exists_getElem? {e : ℕ} {p q : ℕ → ℕ} :
    q ∈ evalType2 e p ↔
      ∀ k : ℕ, ∃ n : ℕ, (wordMachineType2 e (prefixWord p n))[k]? = some (q k) :=
  (isPrefixMonotone_wordMachineType2 e).mem_evalWordMachine_iff_exists_getElem?

/-- Domain characterization of `evalType2 e p` via unbounded output prefix lengths. -/
theorem evalType2_dom_iff {e : ℕ} {p : ℕ → ℕ} :
    (evalType2 e p).Dom ↔
      ∀ k : ℕ, ∃ n : ℕ, k < (wordMachineType2 e (prefixWord p n)).length :=
  (isPrefixMonotone_wordMachineType2 e).evalWordMachine_dom_iff

/-- The indexed word machine `wordMachineType2` is binary primitive recursive in `(e, w)`. -/
theorem primrec_wordMachineType2 : Primrec₂ wordMachineType2 := by
  have hstep : Primrec₂ fun (ew : ℕ × List ℕ) (k : ℕ) ↦
      rawStepType2 (Denumerable.ofNat Nat.Partrec.Code ew.1) ew.2 k :=
    (primrec_rawStepType2.comp
      ((((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂
  have hidx : Primrec fun ew : ℕ × List ℕ ↦
      (List.range ew.2.length).findIdx fun k ↦
        !(rawStepType2 (Denumerable.ofNat Nat.Partrec.Code ew.1) ew.2 k).isSome :=
    Primrec.list_findIdx (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.not.comp (Primrec.option_isSome.comp hstep)).to₂
  exact Primrec.of_eq (Primrec.listFilterMap (Primrec.list_range.comp hidx) hstep) fun ew ↦
    (wordMachineOfStep_def (rawStepType2 (Denumerable.ofNat Nat.Partrec.Code ew.1)) ew.2).symm

/-- The indexed word machine `wordMachineType2` is binary computable in `(e, w)`. -/
theorem computable_wordMachineType2 : Computable₂ wordMachineType2 :=
  primrec_wordMachineType2.to_comp

/-- Every operator `evalType2 e` in the enumeration is Type-2 computable. -/
theorem isType2Computable_evalType2 (e : ℕ) : IsType2Computable (evalType2 e) :=
  isType2Computable_iff.mpr
    ⟨wordMachineType2 e, computable_wordMachineType2.comp (Computable.const e) Computable.id,
      isPrefixMonotone_wordMachineType2 e, rfl⟩

/-- Every operator `evalType2 e` in the enumeration is Type-2 continuous. -/
theorem isType2Continuous_evalType2 (e : ℕ) : IsType2Continuous (evalType2 e) :=
  (isType2Computable_evalType2 e).isType2Continuous

/-- Universal Type-2 computable partial stream operator $\mathsf{U}$ on Baire space. -/
noncomputable def univType2 (p : ℕ → ℕ) : Part (ℕ → ℕ) := evalType2 (p 0) (tailStream p)

/-- Definitional equality for `univType2`. -/
theorem univType2_def (p : ℕ → ℕ) : univType2 p = evalType2 (p 0) (tailStream p) := by rfl

/-- Evaluating `univType2` on `prependTag e p` recovers `evalType2 e p`. -/
@[simp, grind =]
theorem univType2_prependTag (e : ℕ) (p : ℕ → ℕ) :
    univType2 (prependTag e p) = evalType2 e p := by rw [univType2_def]; simp

/-- The universal partial stream operator `univType2` is Type-2 computable. -/
theorem isType2Computable_univType2 : IsType2Computable univType2 := by
  let φ : List ℕ → List ℕ := fun w ↦ (w.head?.map fun e ↦ wordMachineType2 e w.tail).getD []
  have hcomp : Computable φ :=
    (Primrec.option_getD.comp (Primrec.option_map Primrec.list_head?
      (primrec_wordMachineType2.comp Primrec.snd (Primrec.list_tail.comp Primrec.fst)).to₂)
      (Primrec.const [])).to_comp
  have hmono : IsPrefixMonotone φ := by
    rw [isPrefixMonotone_iff]
    rintro (_ | ⟨a, u⟩) (_ | ⟨b, v⟩) huv
    · simp [φ]
    · simp [φ]
    · rcases huv with ⟨t, ht⟩; simp at ht
    · obtain ⟨rfl, huv'⟩ := List.cons_prefix_cons.mp huv
      exact isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 a) huv'
  refine isType2Computable_iff.mpr ⟨φ, hcomp, hmono, PFun.ext fun p q ↦ ?_⟩
  rw [univType2_def, mem_evalType2_iff_exists_getElem?,
    hmono.mem_evalWordMachine_iff_exists_getElem?]
  refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k; exact ⟨n + 1, by simpa [φ, prefixWord_succ_cons] using hn⟩
  · obtain ⟨n, hn⟩ := hall k
    cases n with
    | zero => simp [φ] at hn
    | succ m => exact ⟨m, by simpa [φ, prefixWord_succ_cons] using hn⟩

/-- The universal partial stream operator `univType2` is Type-2 continuous. -/
theorem isType2Continuous_univType2 : IsType2Continuous univType2 :=
  isType2Computable_univType2.isType2Continuous

/-- Code-evaluation soundness for `rawStepType2` on a prefix-monotone word machine `φ`. -/
theorem evalWordMachine_wordMachineOfStep_rawStepType2_eq {φ : List ℕ → List ℕ}
    (hφ : IsPrefixMonotone φ) {c : Nat.Partrec.Code}
    (hc : ∀ (w : List ℕ) (k : ℕ), c.eval (Encodable.encode (w, k)) = Part.ofOption (φ w)[k]?) :
    evalWordMachine (wordMachineOfStep (rawStepType2 c)) = evalWordMachine φ := by
  have hsound : ∀ (w : List ℕ) (k b : ℕ), rawStepType2 c w k = some b → (φ w)[k]? = some b := by
    intro w k b hraw; rw [rawStepType2_def] at hraw
    obtain ⟨m, -, hevaln⟩ := List.mem_filterMap.mp (List.mem_of_head? hraw)
    have heval : b ∈ c.eval (Encodable.encode (w.take m.unpair.1, k)) :=
      Nat.Partrec.Code.evaln_sound hevaln
    rw [hc, Part.mem_ofOption, Option.mem_def] at heval
    exact hφ.getElem?_eq_some (List.take_prefix m.unpair.1 w) heval
  refine PFun.ext fun p q ↦ ?_
  rw [(isPrefixConsistent_rawStepType2 c).mem_evalWordMachine_wordMachineOfStep_iff,
    hφ.mem_evalWordMachine_iff_exists_getElem?]
  refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k; exact ⟨n, hsound (prefixWord p n) k (q k) hn⟩
  · obtain ⟨n₀, hn₀⟩ := hall k
    have heval : q k ∈ c.eval (Encodable.encode (prefixWord p n₀, k)) := by
      rw [hc, Part.mem_ofOption, Option.mem_def]; exact hn₀
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp heval
    let m₀ := Nat.pair n₀ s; let N := max n₀ (m₀ + 1)
    have hm₀_mem : m₀ ∈ List.range (prefixWord p N).length := by
      rw [length_prefixWord, List.mem_range]
      exact lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_right n₀ (m₀ + 1))
    have htake : (prefixWord p N).take m₀.unpair.1 = prefixWord p n₀ := by
      simpa [m₀] using take_prefixWord p (le_max_left n₀ (m₀ + 1))
    have hb_mem : q k ∈ (List.range (prefixWord p N).length).filterMap fun m ↦
        Nat.Partrec.Code.evaln m.unpair.2 c
          (Encodable.encode ((prefixWord p N).take m.unpair.1, k)) := by
      refine List.mem_filterMap.mpr ⟨m₀, hm₀_mem, ?_⟩
      have hm₀_snd : m₀.unpair.2 = s := by simp [m₀]
      rw [hm₀_snd, htake]; exact hs
    obtain ⟨b', hb'⟩ := exists_head?_eq_some_of_mem hb_mem
    have hb'_raw : rawStepType2 c (prefixWord p N) k = some b' := by
      rw [rawStepType2_def]; exact hb'
    have hφN₁ : (φ (prefixWord p N))[k]? = some b' := hsound (prefixWord p N) k b' hb'_raw
    have hφN₂ : (φ (prefixWord p N))[k]? = some (q k) :=
      hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left n₀ (m₀ + 1))) hn₀
    exact ⟨N, Option.some.inj (hφN₁.symm.trans hφN₂) ▸ hb'_raw⟩

/-- Evaluating `evalType2` at `Encodable.encode c` yields `evalWordMachine φ`. -/
theorem evalType2_encode_eq {φ : List ℕ → List ℕ} (hφ : IsPrefixMonotone φ)
    {c : Nat.Partrec.Code}
    (hc : ∀ (w : List ℕ) (k : ℕ), c.eval (Encodable.encode (w, k)) = Part.ofOption (φ w)[k]?) :
    evalType2 (Encodable.encode c) = evalWordMachine φ := by
  have hwm : wordMachineType2 (Encodable.encode c) = wordMachineOfStep (rawStepType2 c) :=
    funext fun w ↦ by rw [wordMachineType2_def, Denumerable.ofNat_encode]
  rw [evalType2_def, hwm]
  exact evalWordMachine_wordMachineOfStep_rawStepType2_eq hφ hc

private lemma exists_code_family_of_type2Computable {α : Type*} [Primcodable α]
    {F : α → (ℕ → ℕ) →. (ℕ → ℕ)} {G : (ℕ → ℕ) →. (ℕ → ℕ)} (hG : IsType2Computable G)
    (hGF : ∀ (a : α) (p : ℕ → ℕ), G (prependTag (Encodable.encode a) p) = F a p) :
    ∃ (φ : α → List ℕ → List ℕ) (codeOf : α → Nat.Partrec.Code),
      Primrec codeOf ∧ (∀ a : α, IsPrefixMonotone (φ a)) ∧
        (∀ a : α, evalWordMachine (φ a) = F a) ∧
        ∀ (a : α) (w : List ℕ) (k : ℕ),
          (codeOf a).eval (Encodable.encode (w, k)) = Part.ofOption (φ a w)[k]? := by
  obtain ⟨ψ, hcomp, hmono, rfl⟩ := isType2Computable_iff.mp hG
  let φ : α → List ℕ → List ℕ := fun a w ↦ ψ (Encodable.encode a :: w)
  have hφ_mono : ∀ a : α, IsPrefixMonotone (φ a) := fun a ↦
    isPrefixMonotone_iff.mpr fun _ _ huv ↦
      isPrefixMonotone_iff.mp hmono (List.cons_prefix_cons.mpr ⟨rfl, huv⟩)
  have hφ_eval : ∀ a : α, evalWordMachine (φ a) = F a := fun a ↦ by
    refine PFun.ext fun p q ↦ ?_
    rw [← hGF a p, (hφ_mono a).mem_evalWordMachine_iff_exists_getElem?,
      hmono.mem_evalWordMachine_iff_exists_getElem?]
    refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hall k
      exact ⟨m + 1, by simpa [φ, prefixWord_prependTag_succ] using hm⟩
    · obtain ⟨n, hn⟩ := hall k
      cases n with
      | zero => rw [prefixWord_zero] at hn; exact ⟨0, hmono.getElem?_eq_some List.nil_prefix hn⟩
      | succ m => exact ⟨m, by simpa [φ, prefixWord_prependTag_succ] using hn⟩
  let uStep : ℕ →. ℕ := fun x ↦
    (Part.ofOption (Encodable.decode (α := List ℕ × ℕ) x.unpair.2)).bind fun wk ↦
      Part.ofOption (ψ (x.unpair.1 :: wk.1))[wk.2]?
  have huStep : Nat.Partrec uStep := by
    apply Partrec.nat_iff.mp
    have hdec : Partrec fun x : ℕ ↦
        Part.ofOption (Encodable.decode (α := List ℕ × ℕ) x.unpair.2) :=
      Computable.ofOption (Computable.decode.comp (Computable.snd.comp Computable.unpair))
    have hbody : Computable fun p : ℕ × (List ℕ × ℕ) ↦ (ψ (p.1.unpair.1 :: p.2.1))[p.2.2]? :=
      Computable.list_getElem?.comp
        (hcomp.comp (Computable.list_cons.comp
          (Computable.fst.comp (Computable.unpair.comp Computable.fst))
          (Computable.fst.comp Computable.snd)))
        (Computable.snd.comp Computable.snd)
    exact hdec.bind (Computable.ofOption hbody).to₂
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.mp huStep
  let codeOf : α → Nat.Partrec.Code := fun a ↦ c₀.curry (Encodable.encode a)
  have hprim : Primrec codeOf :=
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.encode
  exact ⟨φ, codeOf, hprim, hφ_mono, hφ_eval, fun a w k ↦ by simp [codeOf, hc₀, uStep, φ]⟩

/-- Surjectivity of `evalType2` onto `IsType2Computable`. -/
theorem exists_evalType2_eq {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F) :
    ∃ e : ℕ, evalType2 e = F := by
  have hG : IsType2Computable (fun x ↦ F (tailStream x)) := by
    have hcomp := hF.comp isType2Computable_tailStream
    have heq : (fun p ↦ (Part.some (tailStream p)).bind F : (ℕ → ℕ) →. (ℕ → ℕ)) =
        fun x ↦ F (tailStream x) := funext fun p ↦ Part.bind_some (tailStream p) F
    exact heq ▸ hcomp
  obtain ⟨φ, codeOf, -, hφ_mono, hφ_eval, hc⟩ :=
    exists_code_family_of_type2Computable (α := Unit) (F := fun _ ↦ F) hG (fun _ _ ↦ by simp)
  exact ⟨Encodable.encode (codeOf ()),
    (evalType2_encode_eq (hφ_mono ()) (hc ())).trans (hφ_eval ())⟩

/-- Characterization of Type-2 computable partial stream operators as `evalType2 e`. -/
@[grind =]
theorem isType2Computable_iff_exists_evalType2 {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2Computable F ↔ ∃ e : ℕ, evalType2 e = F :=
  ⟨exists_evalType2_eq, fun ⟨e, h⟩ ↦ h ▸ isType2Computable_evalType2 e⟩

/-- Uniform primitive recursive `s-m-n` theorem for `evalType2`. -/
theorem exists_primrec_index_of_family {α : Type*} [Primcodable α]
    {F : α → (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ (a : α) (p : ℕ → ℕ), G (prependTag (Encodable.encode a) p) = F a p) :
    ∃ idx : α → ℕ, Primrec idx ∧ ∀ a : α, evalType2 (idx a) = F a := by
  obtain ⟨G, hG, hGF⟩ := hF
  obtain ⟨φ, codeOf, hprim, hφ_mono, hφ_eval, hc⟩ := exists_code_family_of_type2Computable hG hGF
  exact ⟨fun a ↦ Encodable.encode (codeOf a), Primrec.encode.comp hprim,
    fun a ↦ (evalType2_encode_eq (hφ_mono a) (hc a)).trans (hφ_eval a)⟩

/-- Uniform computable `s-m-n` theorem for `evalType2`. -/
theorem exists_computable_index_of_family {α : Type*} [Primcodable α]
    {F : α → (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ (a : α) (p : ℕ → ℕ), G (prependTag (Encodable.encode a) p) = F a p) :
    ∃ idx : α → ℕ, Computable idx ∧ ∀ a : α, evalType2 (idx a) = F a := by
  obtain ⟨idx, hprim, hidx⟩ := exists_primrec_index_of_family hF
  exact ⟨idx, hprim.to_comp, hidx⟩

private lemma eval_comp_id_iterate (c : Nat.Partrec.Code) (j : ℕ) :
    (((fun d : Nat.Partrec.Code ↦ d.comp Nat.Partrec.Code.id)^[j] c)).eval = c.eval := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]; funext x; refine Part.ext fun z ↦ ?_
    simp only [Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_id,
      show ∀ (p : Part ℕ) (f : ℕ →. ℕ), (p >>= f) = p.bind fun y ↦ f y from fun _ _ ↦ rfl,
      Part.mem_bind_iff, Part.mem_some_iff, exists_eq_left]

private lemma add_le_encode_comp_id_iterate (c : Nat.Partrec.Code) (j : ℕ) :
    Encodable.encode c + j ≤
      Encodable.encode ((fun d : Nat.Partrec.Code ↦ d.comp Nat.Partrec.Code.id)^[j] c) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hlt := (Nat.Partrec.Code.encode_lt_comp c Nat.Partrec.Code.id).1
    have hstep := ih (c.comp Nat.Partrec.Code.id)
    omega

/-- Uniform primitive recursive `s-m-n` theorem with arbitrarily large indices for `evalType2`. -/
theorem exists_primrec_index_gt_of_family {α : Type*} [Primcodable α]
    {F : α → (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ (a : α) (p : ℕ → ℕ), G (prependTag (Encodable.encode a) p) = F a p) :
    ∃ idx : α → ℕ → ℕ, Primrec₂ idx ∧
      ∀ (a : α) (k : ℕ), k < idx a k ∧ evalType2 (idx a k) = F a := by
  obtain ⟨G, hG, hGF⟩ := hF
  obtain ⟨φ, codeOf, hprim, hφ_mono, hφ_eval, hc⟩ := exists_code_family_of_type2Computable hG hGF
  let padCode : α → ℕ → Nat.Partrec.Code := fun a k ↦
    (fun d : Nat.Partrec.Code ↦ d.comp Nat.Partrec.Code.id)^[k + 1] (codeOf a)
  have hpad_prim : Primrec₂ padCode :=
    (Primrec.nat_iterate (Primrec.succ.comp Primrec.snd) (hprim.comp Primrec.fst)
      (Nat.Partrec.Code.primrec₂_comp.comp Primrec.snd
        (Primrec.const Nat.Partrec.Code.id)).to₂).to₂
  refine ⟨fun a k ↦ Encodable.encode (padCode a k),
    (Primrec.encode.comp hpad_prim).to₂, fun a k ↦ ⟨?_, ?_⟩⟩
  · have hle := add_le_encode_comp_id_iterate (codeOf a) (k + 1)
    dsimp only [padCode]; omega
  · have heval : ∀ (w : List ℕ) (m : ℕ),
        (padCode a k).eval (Encodable.encode (w, m)) = Part.ofOption (φ a w)[m]? := fun w m ↦ by
      rw [eval_comp_id_iterate]; exact hc a w m
    exact (evalType2_encode_eq (hφ_mono a) heval).trans (hφ_eval a)

/-- Uniform computable `s-m-n` theorem with arbitrarily large indices for `evalType2`. -/
theorem exists_computable_index_gt_of_family {α : Type*} [Primcodable α]
    {F : α → (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ (a : α) (p : ℕ → ℕ), G (prependTag (Encodable.encode a) p) = F a p) :
    ∃ idx : α → ℕ → ℕ, Computable₂ idx ∧
      ∀ (a : α) (k : ℕ), k < idx a k ∧ evalType2 (idx a k) = F a := by
  obtain ⟨idx, hprim, hidx⟩ := exists_primrec_index_gt_of_family hF
  exact ⟨idx, hprim.to_comp, hidx⟩

/-- Kleene's second recursion theorem for `evalType2`: every tag-uniform Type-2 computable indexed
family `F : ℕ → (ℕ → ℕ) →. (ℕ → ℕ)` admits a fixed-point index `e` with `evalType2 e = F e`. -/
theorem exists_fixed_point_evalType2 {F : ℕ → (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ (e : ℕ) (p : ℕ → ℕ), G (prependTag e p) = F e p) :
    ∃ e : ℕ, evalType2 e = F e := by
  obtain ⟨G, hG, hGF⟩ := hF
  obtain ⟨φ, codeOf, hprim, hφ_mono, hφ_eval, hc⟩ :=
    exists_code_family_of_type2Computable (α := ℕ) hG (fun e p ↦ by simpa using hGF e p)
  obtain ⟨c, hc_fix⟩ := Nat.Partrec.Code.fixed_point (hprim.comp Primrec.encode).to_comp
  have hc_eval : ∀ (w : List ℕ) (k : ℕ),
      c.eval (Encodable.encode (w, k)) = Part.ofOption (φ (Encodable.encode c) w)[k]? :=
    fun w k ↦ by rw [← hc_fix]; exact hc (Encodable.encode c) w k
  exact ⟨Encodable.encode c,
    (evalType2_encode_eq (hφ_mono (Encodable.encode c)) hc_eval).trans
      (hφ_eval (Encodable.encode c))⟩

end EvalType2

section StutterZero

/-- Total zero-stuttering simulation stream for `evalType2 e p`: at step `s`, emits the
`s.unpair.1`-th output of `wordMachineType2 e (prefixWord p s.unpair.2)` or `0` if unavailable. -/
def stutterZeroStream (e : ℕ) (p : ℕ → ℕ) : ℕ → ℕ :=
  fun s ↦ ((wordMachineType2 e (prefixWord p s.unpair.2))[s.unpair.1]?).getD 0

/-- Definitional equality for `stutterZeroStream`. -/
theorem stutterZeroStream_def (e : ℕ) (p : ℕ → ℕ) :
    stutterZeroStream e p =
      fun s ↦ ((wordMachineType2 e (prefixWord p s.unpair.2))[s.unpair.1]?).getD 0 := by rfl

/-- Coordinatewise evaluation of `stutterZeroStream`. -/
@[simp, grind =]
theorem stutterZeroStream_apply (e : ℕ) (p : ℕ → ℕ) (s : ℕ) :
    stutterZeroStream e p s =
      ((wordMachineType2 e (prefixWord p s.unpair.2))[s.unpair.1]?).getD 0 := by rfl

/-- Evaluating `stutterZeroStream e p` at a paired step `Nat.pair k n`. -/
@[grind =]
theorem stutterZeroStream_pair (e : ℕ) (p : ℕ → ℕ) (k n : ℕ) :
    stutterZeroStream e p (Nat.pair k n) =
      ((wordMachineType2 e (prefixWord p n))[k]?).getD 0 := by simp

/-- A positive value `m + 1` belongs to `Set.range (stutterZeroStream e p)` iff some finite prefix
of `p` causes `wordMachineType2 e` to emit `m + 1`. -/
theorem mem_range_stutterZeroStream_succ_iff (e : ℕ) (p : ℕ → ℕ) (m : ℕ) :
    m + 1 ∈ Set.range (stutterZeroStream e p) ↔
      ∃ n : ℕ, m + 1 ∈ wordMachineType2 e (prefixWord p n) := by
  simp only [Set.mem_range, List.mem_iff_getElem?]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨n, k, hk⟩ ↦ ⟨Nat.pair k n, by simp [hk]⟩⟩
  rw [stutterZeroStream_apply] at hs
  cases hget : (wordMachineType2 e (prefixWord p s.unpair.2))[s.unpair.1]? with
  | none => simp [hget] at hs
  | some v => simp only [hget, Option.getD_some] at hs; exact ⟨s.unpair.2, s.unpair.1, hs ▸ hget⟩

/-- Whenever `q ∈ evalType2 e p`, `stutterZeroStream e p` has the exact same nonzero range. -/
theorem mem_range_stutterZeroStream_succ_iff_of_mem_evalType2 {e : ℕ} {p q : ℕ → ℕ}
    (hq : q ∈ evalType2 e p) (m : ℕ) :
    m + 1 ∈ Set.range (stutterZeroStream e p) ↔ m + 1 ∈ Set.range q := by
  rw [mem_range_stutterZeroStream_succ_iff]
  have hall := mem_evalType2_iff_exists_getElem?.mp hq
  simp only [Set.mem_range, List.mem_iff_getElem?]
  refine ⟨fun ⟨n, k, hnk⟩ ↦ ?_, fun ⟨k, hqk⟩ ↦ ?_⟩
  · obtain ⟨n', hn'⟩ := hall k
    have h₁ := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (le_max_left n n')) hnk
    have h₂ := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'
    exact ⟨k, Option.some.inj (h₂.symm.trans h₁)⟩
  · obtain ⟨n, hn⟩ := hall k; exact ⟨n, k, hqk ▸ hn⟩

/-- Uncurried Type-2 computability of `stutterZeroStream` from a tagged input stream. -/
theorem isType2Computable_stutterZeroStream_uncurry :
    IsType2Computable
      (fun x : ℕ → ℕ ↦ Part.some (stutterZeroStream (x 0) (tailStream x))) := by
  let req : List ℕ → ℕ → ℕ := fun _ s ↦ s.unpair.2 + 1
  let out : List ℕ → ℕ → ℕ := fun w s ↦
    ((wordMachineType2 ((w[0]?).getD 0) (w.tail.take s.unpair.2))[s.unpair.1]?).getD 0
  have hreq_comp : Computable₂ req :=
    (Computable.succ.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))).to₂
  have he : Computable fun ws : List ℕ × ℕ ↦ (ws.1[0]?).getD 0 :=
    Primrec.option_getD.to_comp.comp
      (Computable.list_getElem?.comp Computable.fst (Computable.const 0)) (Computable.const 0)
  have htake : Computable fun ws : List ℕ × ℕ ↦ ws.1.tail.take ws.2.unpair.2 :=
    Primrec.list_take.to_comp.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))
      (Primrec.list_tail.to_comp.comp Computable.fst)
  have hget : Computable fun ws : List ℕ × ℕ ↦
      (wordMachineType2 ((ws.1[0]?).getD 0) (ws.1.tail.take ws.2.unpair.2))[ws.2.unpair.1]? :=
    Computable.list_getElem?.comp (computable_wordMachineType2.comp he htake)
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  have hout_comp : Computable₂ out :=
    (Primrec.option_getD.to_comp.comp hget (Computable.const 0)).to₂
  refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
    (fun u v s huv hs ↦ ?_) (fun x s ↦ ⟨s.unpair.2 + 1, le_rfl, ?_⟩)
  · cases u with
    | nil => simp [req] at hs
    | cons a u' =>
      cases v with
      | nil => rcases huv with ⟨t, ht⟩; simp at ht
      | cons b v' =>
        obtain ⟨rfl, ⟨t, rfl⟩⟩ := List.cons_prefix_cons.mp huv
        simp [out, List.take_append_of_le_length (Nat.succ_le_succ_iff.mp hs)]
  · simp [out, prefixWord_succ_cons, List.take_of_length_le (show
      (prefixWord (tailStream x) s.unpair.2).length ≤ s.unpair.2 by simp)]

/-- For every index `e`, `stutterZeroStream e` is a total Type-2 computable stream operator. -/
theorem isType2Computable_stutterZeroStream (e : ℕ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (stutterZeroStream e p)) := by
  have hcomp := isType2Computable_stutterZeroStream_uncurry.comp (isType2Computable_prependTag e)
  have heq : (fun p : ℕ → ℕ ↦ (Part.some (prependTag e p)).bind
      fun x ↦ Part.some (stutterZeroStream (x 0) (tailStream x))) =
      fun p : ℕ → ℕ ↦ Part.some (stutterZeroStream e p) := funext fun p ↦ by simp
  exact heq ▸ hcomp

/-- Uniform total zero-stuttering simulation for `evalType2`: there is a primitive recursive
index map `stutterZeroIdx : ℕ → ℕ` such that `evalType2 (stutterZeroIdx e) p` always halts with
`stutterZeroStream e p`, preserving nonzero output range whenever `evalType2 e p` halts. -/
theorem exists_primrec_stutterZero_evalType2 :
    ∃ stutterZeroIdx : ℕ → ℕ, Primrec stutterZeroIdx ∧
      (∀ (e : ℕ) (p : ℕ → ℕ),
        evalType2 (stutterZeroIdx e) p = Part.some (stutterZeroStream e p)) ∧
      (∀ (e : ℕ) (p : ℕ → ℕ), (evalType2 (stutterZeroIdx e) p).Dom) ∧
      ∀ (e : ℕ) (p q r : ℕ → ℕ), q ∈ evalType2 e p → r ∈ evalType2 (stutterZeroIdx e) p →
        ∀ m : ℕ, (m + 1 ∈ Set.range r ↔ m + 1 ∈ Set.range q) := by
  obtain ⟨stutterZeroIdx, hprim, heval⟩ := exists_primrec_index_of_family (α := ℕ)
    (F := fun e p ↦ Part.some (stutterZeroStream e p))
    ⟨fun x ↦ Part.some (stutterZeroStream (x 0) (tailStream x)),
      isType2Computable_stutterZeroStream_uncurry, fun e p ↦ by simp⟩
  have happ (e : ℕ) (p : ℕ → ℕ) :
      evalType2 (stutterZeroIdx e) p = Part.some (stutterZeroStream e p) := congrFun (heval e) p
  refine ⟨stutterZeroIdx, hprim, happ, fun e p ↦ by simp [happ e p], fun e p q r hq hr m ↦ ?_⟩
  rw [happ e p, Part.mem_some_iff] at hr; subst hr
  exact mem_range_stutterZeroStream_succ_iff_of_mem_evalType2 hq m

end StutterZero

section FrequentlyZero

private def anyUpTo (R : List ℕ → ℕ → Bool) (w : List ℕ) : ℕ → ℕ → Bool
  | 0, k => R (w.take 0) k
  | j + 1, k => anyUpTo R w j k || R (w.take (j + 1)) k

private lemma anyUpTo_eq_true_iff {R : List ℕ → ℕ → Bool} {w : List ℕ} {j k : ℕ} :
    anyUpTo R w j k = true ↔ ∃ m ≤ j, R (w.take m) k = true := by
  induction j with
  | zero => simp [anyUpTo]
  | succ j ih =>
    simp only [anyUpTo, Bool.or_eq_true, ih]; refine ⟨?_, ?_⟩
    · rintro (⟨m, hm, hR⟩ | hR)
      · exact ⟨m, Nat.le_succ_of_le hm, hR⟩
      · exact ⟨j + 1, le_rfl, hR⟩
    · rintro ⟨m, hm, hR⟩
      rcases lt_or_eq_of_le hm with hlt | rfl
      · exact .inl ⟨m, Nat.lt_succ_iff.mp hlt, hR⟩
      · exact .inr hR

private lemma anyUpTo_congr_prefix {R : List ℕ → ℕ → Bool} {u v : List ℕ} {j k : ℕ}
    (huv : u <+: v) (hj : j ≤ u.length) : anyUpTo R v j k = anyUpTo R u j k := by
  rcases huv with ⟨t, rfl⟩; induction j with
  | zero => simp [anyUpTo]
  | succ j ih =>
    simp only [anyUpTo, ih ((Nat.le_succ j).trans hj), List.take_append_of_le_length hj]

private def zerosCountWord (R : List ℕ → ℕ → Bool) (w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => let k := zerosCountWord R w j; bif anyUpTo R w j k then k + 1 else k

private lemma zerosCountWord_congr_prefix {R : List ℕ → ℕ → Bool} {u v : List ℕ} {s : ℕ}
    (huv : u <+: v) (hs : s ≤ u.length) : zerosCountWord R v s = zerosCountWord R u s := by
  induction s with
  | zero => rfl
  | succ j ih =>
    have hj : j ≤ u.length := (Nat.le_succ j).trans hs
    simp only [zerosCountWord, ih hj, anyUpTo_congr_prefix huv hj]

/-- Uniform $\Pi^0_2$ to infinitely-many-zeroes compiler: for any computable binary predicate
`R : List ℕ → ℕ → Bool`, there exists a total Type-2 computable $\{0, 1\}$-valued stream map `Z`
assuming `0` infinitely often iff `∀ k, ∃ m, R (prefixWord x m) k = true`. -/
theorem exists_isType2Computable_frequently_zero_iff {R : List ℕ → ℕ → Bool}
    (hR : Computable₂ R) :
    ∃ Z : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun x ↦ Part.some (Z x)) ∧
      (∀ (x : ℕ → ℕ) (s : ℕ), Z x s ≤ 1) ∧
      ∀ x : ℕ → ℕ, (∃ᶠ s in Filter.atTop, Z x s = 0) ↔
        ∀ k : ℕ, ∃ m : ℕ, R (prefixWord x m) k = true := by
  have hany_comp : Computable fun q : (List ℕ × ℕ) × ℕ ↦ anyUpTo R q.1.1 q.1.2 q.2 := by
    have hbase : Computable fun q : (List ℕ × ℕ) × ℕ ↦ R (q.1.1.take 0) q.2 :=
      hR.comp (Primrec.const []).to_comp Computable.snd
    have hstep : Computable₂ fun (q : (List ℕ × ℕ) × ℕ) (p : ℕ × Bool) ↦
        p.2 || R (q.1.1.take (p.1 + 1)) q.2 :=
      (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Primrec.list_take.to_comp.comp
          (Computable.succ.comp (Computable.fst.comp Computable.snd))
          (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.snd.comp Computable.fst))).to₂
    refine (Computable.nat_rec (Computable.snd.comp Computable.fst) hbase hstep).of_eq fun q ↦ ?_
    dsimp only; induction q.1.2 with | zero => rfl | succ _ ih => dsimp only [anyUpTo]; rw [← ih]
  have hcount_comp : Computable₂ (zerosCountWord R) := by
    refine Computable.of_eq (Computable.nat_rec Computable.snd (Computable.const 0)
      (Computable.cond (hany_comp.comp (((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp Computable.snd)).pair (Computable.snd.comp Computable.snd)))
        (Computable.succ.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).to₂) fun ws ↦ ?_
    dsimp only; induction ws.2 with
    | zero => rfl | succ _ ih => dsimp only [zerosCountWord]; rw [← ih]
  let out : List ℕ → ℕ → ℕ := fun w s ↦ bif anyUpTo R w s (zerosCountWord R w s) then 0 else 1
  have hout_comp : Computable₂ out :=
    (Computable.cond (hany_comp.comp (Computable.id.pair hcount_comp))
      (Computable.const 0) (Computable.const 1)).to₂
  let Z : (ℕ → ℕ) → (ℕ → ℕ) := fun x s ↦ out (prefixWord x s) s
  have hZ_comp : IsType2Computable (fun x ↦ Part.some (Z x)) := by
    refine IsType2Computable.of_req_out (req := fun _ s ↦ s)
      Computable.snd.to₂ hout_comp (fun _ _ _ _ _ ↦ rfl) (fun u v s huv hs ↦ ?_)
      (fun x s ↦ ⟨s, le_rfl, rfl⟩)
    dsimp only [out]; rw [zerosCountWord_congr_prefix huv hs, anyUpTo_congr_prefix huv hs]
  refine ⟨Z, hZ_comp, fun x s ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [Z, out]
    cases anyUpTo R (prefixWord x s) s (zerosCountWord R (prefixWord x s) s) <;> simp
  · let C : ℕ → ℕ := fun s ↦ zerosCountWord R (prefixWord x s) s
    have hC_step : ∀ s : ℕ,
        C (s + 1) = bif anyUpTo R (prefixWord x s) s (C s) then C s + 1 else C s := fun s ↦ by
      have hpfx : prefixWord x s <+: prefixWord x (s + 1) :=
        prefixWord_isPrefix_iff.mpr (Nat.le_succ s)
      have hlen : s ≤ (prefixWord x s).length := by simp
      dsimp only [C, zerosCountWord]
      rw [zerosCountWord_congr_prefix hpfx hlen, anyUpTo_congr_prefix hpfx hlen]
    have hC_mono : Monotone C := monotone_nat_of_le_succ fun s ↦ by
      rw [hC_step s]; cases anyUpTo R (prefixWord x s) s (C s) <;> simp
    have hZ_zero_iff (s : ℕ) : Z x s = 0 ↔ anyUpTo R (prefixWord x s) s (C s) = true := by
      dsimp only [Z, out, C]
      cases anyUpTo R (prefixWord x s) s (zerosCountWord R (prefixWord x s) s) <;> simp
    have hC_inv : ∀ s k : ℕ, k < C s → ∃ m : ℕ, R (prefixWord x m) k = true := by
      intro s; induction s with
      | zero => intro k hk; simp [C, zerosCountWord] at hk
      | succ s ih =>
        intro k hk; rw [hC_step s] at hk
        cases hany : anyUpTo R (prefixWord x s) s (C s)
        · simp only [hany, Bool.cond_false] at hk; exact ih k hk
        · simp only [hany, Bool.cond_true] at hk
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
          · exact ih k hlt
          · obtain ⟨m, hm, hRm⟩ := anyUpTo_eq_true_iff.mp hany
            rw [take_prefixWord x hm] at hRm; exact ⟨m, hRm⟩
    rw [Filter.frequently_atTop]
    refine ⟨fun hfreq k ↦ ?_, fun hall s₀ ↦ ?_⟩
    · have hunb : ∀ n : ℕ, ∃ s : ℕ, n ≤ C s := by
        intro n; induction n with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ n ihn =>
          obtain ⟨s₁, hs₁⟩ := ihn; obtain ⟨s₂, hs₁₂, hZ₂⟩ := hfreq s₁
          have hany := (hZ_zero_iff s₂).mp hZ₂; have hle := hC_mono hs₁₂
          refine ⟨s₂ + 1, ?_⟩; rw [hC_step s₂, hany]; simp only [Bool.cond_true]; omega
      obtain ⟨s, hs⟩ := hunb (k + 1); exact hC_inv s k hs
    · obtain ⟨m, hm⟩ := hall (C s₀)
      let S := max s₀ m
      rcases lt_or_eq_of_le (hC_mono (le_max_left s₀ m) : C s₀ ≤ C S) with hlt | heq
      · by_contra hno; push Not at hno
        have hconst : ∀ d : ℕ, s₀ + d ≤ S → C (s₀ + d) = C s₀ := by
          intro d; induction d with
          | zero => simp
          | succ d ihd =>
            intro hd
            have hany : anyUpTo R (prefixWord x (s₀ + d)) (s₀ + d) (C (s₀ + d)) = false := by
              rw [← Bool.not_eq_true, ← hZ_zero_iff]
              exact hno (s₀ + d) (Nat.le_add_right s₀ d)
            rw [← Nat.add_assoc, hC_step (s₀ + d), hany, Bool.cond_false,
              ihd ((Nat.le_succ _).trans hd)]
        have hCS : C S = C s₀ := by
          have hsub : s₀ + (S - s₀) = S := Nat.add_sub_of_le (le_max_left s₀ m)
          simpa [hsub] using hconst (S - s₀) (by omega)
        omega
      · refine ⟨S, le_max_left s₀ m, (hZ_zero_iff S).mpr ?_⟩
        rw [← heq]
        exact anyUpTo_eq_true_iff.mpr ⟨m, le_max_right s₀ m, by
          rwa [take_prefixWord x (le_max_right s₀ m)]⟩

/-- Uniform Type-2 computable $\{0, 1\}$-valued stream compiler characterizing convergence of the
universal operator `univType2` via infinitely many zeroes. -/
theorem exists_isType2Computable_dom_univType2_iff :
    ∃ Z : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun x ↦ Part.some (Z x)) ∧
      (∀ (x : ℕ → ℕ) (s : ℕ), Z x s ≤ 1) ∧
      ∀ x : ℕ → ℕ, (∃ᶠ s in Filter.atTop, Z x s = 0) ↔ (univType2 x).Dom := by
  let R : List ℕ → ℕ → Bool := fun w k ↦
    (w.head?.map fun e ↦ decide (k < (wordMachineType2 e w.tail).length)).getD false
  have hR : Computable₂ R :=
    (Primrec.option_getD.comp (Primrec.option_map (Primrec.list_head?.comp Primrec.fst)
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_length.comp (primrec_wordMachineType2.comp Primrec.snd
          (Primrec.list_tail.comp (Primrec.fst.comp Primrec.fst))))).to₂)
      (Primrec.const false)).to_comp.to₂
  obtain ⟨Z, hZ_comp, hZ_le, hZ_iff⟩ := exists_isType2Computable_frequently_zero_iff hR
  refine ⟨Z, hZ_comp, hZ_le, fun x ↦ (hZ_iff x).trans ?_⟩
  rw [univType2_def, evalType2_dom_iff]; refine forall_congr' fun k ↦ ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩; cases m with
    | zero => simp [R] at hm
    | succ n =>
      simp only [R, prefixWord_succ_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.getD_some] at hm
      exact ⟨n, of_decide_eq_true hm⟩
  · rintro ⟨n, hn⟩; refine ⟨n + 1, ?_⟩
    simp only [R, prefixWord_succ_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Option.getD_some]
    exact decide_eq_true hn

/-- Uniform Type-2 computable $\{0, 1\}$-valued stream compiler characterizing convergence of
`evalType2 e p` from `prependTag e p` via infinitely many zeroes. -/
theorem exists_isType2Computable_dom_evalType2_iff :
    ∃ Z : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun x ↦ Part.some (Z x)) ∧
      (∀ (x : ℕ → ℕ) (s : ℕ), Z x s ≤ 1) ∧
      ∀ (e : ℕ) (p : ℕ → ℕ),
        (∃ᶠ s in Filter.atTop, Z (prependTag e p) s = 0) ↔ (evalType2 e p).Dom := by
  obtain ⟨Z, hZ_comp, hZ_le, hZ_iff⟩ := exists_isType2Computable_dom_univType2_iff
  exact ⟨Z, hZ_comp, hZ_le, fun e p ↦ by simpa using hZ_iff (prependTag e p)⟩

end FrequentlyZero

end Papers.arxiv_2402_13163
