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

import PaperLib.Computability.ComputableAnalysis.Continuity

/-!
# Universal Continuous Enumeration and $G_\delta$ Domains on Baire Space

This module constructs the effective continuous enumeration
$(\Gamma_p)_{p \in \mathbb{N}^\mathbb{N}}$ of Type-2 continuous partial stream operators on Baire
space $\mathbb{N}^\mathbb{N}$ together with its paired Type-2 computability, stream-parametric
computable currying, and exact $G_\delta$-domain topological characterization under standard Lean
axioms for Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch
degrees* (`arXiv:2402.13163v2`):

- `contStep` and `evalCont`: the effective enumeration $(\Gamma_p)_{p \in \mathbb{N}^\mathbb{N}}$
  of `IsType2Continuous` partial stream operators.
- `isType2Computable_evalCont_pair`, `exists_evalCont_eq`, `isType2Continuous_iff_exists_evalCont`,
  and `exists_isType2Computable_evalCont_curry`: universal Type-2 computability of paired
  evaluation, surjectivity onto `IsType2Continuous`, and stream-parametric computable currying.
- `IsType2Continuous.isGδ_dom` and `isType2Continuous_iff_isGδ_dom_and_continuous`: exact
  topological characterization of Type-2 continuous partial stream operators as continuous maps on
  $G_\delta$ domains.

## Main declarations

- `Papers.arxiv_2402_13163.contStep`, `Papers.arxiv_2402_13163.evalCont`.
- `Papers.arxiv_2402_13163.isType2Continuous_evalCont`,
  `Papers.arxiv_2402_13163.isType2Computable_evalCont_pair`,
  `Papers.arxiv_2402_13163.exists_evalCont_eq`,
  `Papers.arxiv_2402_13163.isType2Continuous_iff_exists_evalCont`,
  `Papers.arxiv_2402_13163.exists_isType2Computable_evalCont_curry`.
- `Papers.arxiv_2402_13163.isGδ_dom_of_isType2Continuous`,
  `Papers.arxiv_2402_13163.isType2Continuous_iff_isGδ_dom_and_continuous`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 2
  `\label{sec:background}`, lines 262–264, and Section 3 `\label{thm:jump=w*f*w}`, lines 705–709):
  effective enumeration $(\Gamma_p)_{p \in \mathbb{N}^\mathbb{N}}$ of all partial continuous
  functionals with $G_\delta$ domain on Baire space.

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

private lemma take_prefixWord (p : ℕ → ℕ) {n m : ℕ} (hmn : m ≤ n) :
    (prefixWord p n).take m = prefixWord p m := by
  have hpre : prefixWord p m <+: prefixWord p n := prefixWord_isPrefix_iff.mpr hmn
  rw [List.prefix_iff_eq_take] at hpre; simpa using hpre.symm

end Helpers

section EvalCont

/-- Coordinatewise step function decoded from a Baire-space code stream `p : ℕ → ℕ`: inspects
prefixes `w.take t` for `t ≤ |w|` and returns `v - 1` for the shortest `t` at which
`v = p (encode (w.take t, k))` is nonzero. -/
def contStep (p : ℕ → ℕ) (w : List ℕ) (k : ℕ) : Option ℕ :=
  ((List.range (w.length + 1)).filterMap fun t ↦
    let v := p (Encodable.encode (w.take t, k))
    if v = 0 then none else some (v - 1)).head?

/-- Definitional equality for `contStep`. -/
theorem contStep_def (p : ℕ → ℕ) (w : List ℕ) (k : ℕ) :
    contStep p w k =
      ((List.range (w.length + 1)).filterMap fun t ↦
        let v := p (Encodable.encode (w.take t, k))
        if v = 0 then none else some (v - 1)).head? := by rfl

/-- The partial Type-2 continuous stream operator $\Gamma_p : (\mathbb{N} \to \mathbb{N})
\rightharpoonup (\mathbb{N} \to \mathbb{N})$ coded by $p \in \mathbb{N}^\mathbb{N}$. -/
noncomputable def evalCont (p : ℕ → ℕ) : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep (contStep p))

/-- Definitional equality for `evalCont`. -/
theorem evalCont_def (p : ℕ → ℕ) :
    evalCont p = evalWordMachine (wordMachineOfStep (contStep p)) := by rfl

/-- For every stream `p`, `contStep p` is prefix-consistent on input words. -/
theorem isPrefixConsistent_contStep (p : ℕ → ℕ) : IsPrefixConsistent (contStep p) := by
  rw [isPrefixConsistent_iff]
  intro u v huv k b hb
  refine head?_filterMap_range_of_le (Nat.succ_le_succ huv.length_le) (fun t ht ↦ ?_) hb
  have ht' : t ≤ u.length := Nat.lt_succ_iff.mp ht
  rcases huv with ⟨r, rfl⟩
  rw [List.take_append_of_le_length ht']

/-- Every operator `evalCont p` in the continuous enumeration is Type-2 continuous. -/
theorem isType2Continuous_evalCont (p : ℕ → ℕ) : IsType2Continuous (evalCont p) :=
  isType2Continuous_iff.mpr
    ⟨wordMachineOfStep (contStep p),
      (isPrefixConsistent_contStep p).isPrefixMonotone_wordMachineOfStep, rfl⟩

private def oddWord (W : List ℕ) : List ℕ :=
  (List.range (W.length / 2)).map fun i ↦ W.getD (2 * i + 1) 0

private lemma length_oddWord (W : List ℕ) : (oddWord W).length = W.length / 2 := by
  simp [oddWord]

private lemma oddWord_prefix_of_prefix {W₁ W₂ : List ℕ} (hW : W₁ <+: W₂) :
    oddWord W₁ <+: oddWord W₂ := by
  have hdiv : W₁.length / 2 ≤ W₂.length / 2 := Nat.div_le_div_right hW.length_le
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [oddWord, hdiv]) fun i hi₁ _ ↦ ?_
  simp only [length_oddWord] at hi₁
  have hlt₁ : 2 * i + 1 < W₁.length := by omega
  have hlt₂ : 2 * i + 1 < W₂.length := lt_of_lt_of_le hlt₁ hW.length_le
  simp only [oddWord, List.getElem_take, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂,
    Option.getD_some]
  exact hW.getElem hlt₁

private lemma oddWord_prefixWord (pq : ℕ → ℕ) (N : ℕ) :
    oddWord (prefixWord pq N) = prefixWord (sndStream pq) (N / 2) := by
  refine List.ext_getElem (by simp [oddWord]) fun i hi₁ _ ↦ ?_
  simp only [length_oddWord, length_prefixWord] at hi₁
  have hlt : 2 * i + 1 < N := by omega
  simp only [oddWord, List.getElem_map, List.getElem_range, getElem_prefixWord, sndStream_apply]
  exact getD_prefixWord pq hlt 0

private def pairContBound (W : List ℕ) (k : ℕ) : ℕ :=
  (List.range ((oddWord W).length + 1)).findIdx fun t ↦
    decide (W.length ≤ 2 * Encodable.encode ((oddWord W).take t, k))

private def pairContStep (W : List ℕ) (k : ℕ) : Option ℕ :=
  ((List.range (pairContBound W k)).filterMap fun t ↦
    let v := W.getD (2 * Encodable.encode ((oddWord W).take t, k)) 0
    if v = 0 then none else some (v - 1)).head?

private lemma pairContBound_le (W : List ℕ) (k : ℕ) :
    pairContBound W k ≤ (oddWord W).length + 1 :=
  (List.findIdx_le_length (xs := List.range ((oddWord W).length + 1))).trans_eq List.length_range

private lemma two_mul_encode_lt_of_lt_pairContBound {W : List ℕ} {k t : ℕ}
    (ht : t < pairContBound W k) :
    2 * Encodable.encode ((oddWord W).take t, k) < W.length := by
  have hnot := List.not_of_lt_findIdx ht
  simpa using hnot

private lemma le_two_mul_encode_of_pairContBound_lt {W : List ℕ} {k : ℕ}
    (hlt : pairContBound W k < (oddWord W).length + 1) :
    W.length ≤ 2 * Encodable.encode ((oddWord W).take (pairContBound W k), k) := by
  have hlt_len : ((List.range ((oddWord W).length + 1)).findIdx fun t ↦
      decide (W.length ≤ 2 * Encodable.encode ((oddWord W).take t, k))) <
      (List.range ((oddWord W).length + 1)).length := by
    simpa [pairContBound] using hlt
  have hfound := List.findIdx_getElem (w := hlt_len)
  simpa [pairContBound] using hfound

private lemma pairContBound_mono {W₁ W₂ : List ℕ} (hW : W₁ <+: W₂) (k : ℕ) :
    pairContBound W₁ k ≤ pairContBound W₂ k := by
  have hodd : oddWord W₁ <+: oddWord W₂ := oddWord_prefix_of_prefix hW
  by_contra hgt
  push Not at hgt
  have hlt_len : pairContBound W₂ k < (oddWord W₂).length + 1 :=
    lt_of_lt_of_le hgt ((pairContBound_le W₁ k).trans (Nat.succ_le_succ hodd.length_le))
  have hfound := le_two_mul_encode_of_pairContBound_lt hlt_len
  have ht₁ := two_mul_encode_lt_of_lt_pairContBound hgt
  have hle_odd : pairContBound W₂ k ≤ (oddWord W₁).length := by
    have hb₁ := pairContBound_le W₁ k
    omega
  rcases hodd with ⟨r, hr⟩
  rw [← hr, List.take_append_of_le_length hle_odd] at hfound
  have hlen_le := hW.length_le
  omega

/-- Paired evaluation `pq ↦ evalCont (fstStream pq) (sndStream pq)` of the continuous enumeration
is Type-2 computable on Baire space. -/
theorem isType2Computable_evalCont_pair :
    IsType2Computable (fun pq ↦ evalCont (fstStream pq) (sndStream pq)) := by
  have hodd_prim : Primrec oddWord := by
    have hdiv2 : Primrec fun W : List ℕ ↦ W.length / 2 :=
      (Primrec.nat_div2.comp Primrec.list_length).of_eq fun W ↦ Nat.div2_val W.length
    exact Primrec.list_map (Primrec.list_range.comp hdiv2)
      ((Primrec.list_getD 0).comp Primrec.fst
        (Primrec.succ.comp
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂
  have hbound_prim : Primrec₂ pairContBound := by
    have hpred : Primrec₂ fun (Wk : List ℕ × ℕ) (t : ℕ) ↦
        decide (Wk.1.length ≤ 2 * Encodable.encode ((oddWord Wk.1).take t, Wk.2)) :=
      (Primrec.nat_le.decide.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.encode.comp
            ((Primrec.list_take.comp Primrec.snd
              (hodd_prim.comp (Primrec.fst.comp Primrec.fst))).pair
              (Primrec.snd.comp Primrec.fst))))).to₂
    exact (Primrec.list_findIdx
      (Primrec.list_range.comp
        (Primrec.succ.comp (Primrec.list_length.comp (hodd_prim.comp Primrec.fst))))
      hpred).to₂
  have hstep_prim : Primrec₂ pairContStep := by
    have hv : Primrec fun q : (List ℕ × ℕ) × ℕ ↦
        q.1.1.getD (2 * Encodable.encode ((oddWord q.1.1).take q.2, q.1.2)) 0 :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.encode.comp
            ((Primrec.list_take.comp Primrec.snd
              (hodd_prim.comp (Primrec.fst.comp Primrec.fst))).pair
              (Primrec.snd.comp Primrec.fst))))
    have hitem : Primrec₂ fun (Wk : List ℕ × ℕ) (t : ℕ) ↦
        let v := Wk.1.getD (2 * Encodable.encode ((oddWord Wk.1).take t, Wk.2)) 0
        if v = 0 then none else some (v - 1) :=
      (Primrec.ite (Primrec.eq.comp hv (Primrec.const 0))
        (Primrec.const none)
        (Primrec.option_some.comp (Primrec.nat_sub.comp hv (Primrec.const 1)))).to₂
    exact (Primrec.list_head?.comp
      (Primrec.listFilterMap (Primrec.list_range.comp hbound_prim) hitem)).to₂
  have hcons : IsPrefixConsistent pairContStep := by
    rw [isPrefixConsistent_iff]
    intro W₁ W₂ hW k b hb
    refine head?_filterMap_range_of_le (pairContBound_mono hW k) (fun t ht ↦ ?_) hb
    have hlt₁ := two_mul_encode_lt_of_lt_pairContBound ht
    have hodd : oddWord W₁ <+: oddWord W₂ := oddWord_prefix_of_prefix hW
    have hle_odd : t ≤ (oddWord W₁).length := by
      have hb₁ := pairContBound_le W₁ k
      omega
    rcases hodd with ⟨r, hr⟩
    rw [← hr, List.take_append_of_le_length hle_odd]
    have hlt₂ : 2 * Encodable.encode ((oddWord W₁).take t, k) < W₂.length :=
      lt_of_lt_of_le hlt₁ hW.length_le
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁,
      List.getElem?_eq_getElem hlt₂, Option.getD_some, hW.getElem hlt₁]
  refine IsType2Computable.of_step hstep_prim.to_comp hcons fun pq r ↦ ?_
  rw [evalCont_def,
    (isPrefixConsistent_contStep (fstStream pq)).mem_evalWordMachine_wordMachineOfStep_iff]
  refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k
    let reqP : ℕ := ((List.range (n + 1)).map fun t ↦
      2 * Encodable.encode (prefixWord (sndStream pq) t, k) + 1).foldr max 0
    let N := max (2 * n) reqP
    have hn_div : n ≤ N / 2 := by omega
    have hreq_all : ∀ t ≤ n,
        2 * Encodable.encode (prefixWord (sndStream pq) t, k) < N := by
      intro t ht
      have hmem : 2 * Encodable.encode (prefixWord (sndStream pq) t, k) + 1 ∈
          (List.range (n + 1)).map fun j ↦
            2 * Encodable.encode (prefixWord (sndStream pq) j, k) + 1 :=
        List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩
      have hle_fold : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
        intro xs x hx
        induction xs with
        | nil => simp at hx
        | cons y ys ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hx with rfl | hys
          · exact le_max_left _ _
          · exact (ih hys).trans (le_max_right _ _)
      have hle := (hle_fold _ _ hmem).trans (le_max_right (2 * n) reqP)
      omega
    have hbound_ge : n + 1 ≤ pairContBound (prefixWord pq N) k := by
      by_contra hlt
      push Not at hlt
      have hlt_len : pairContBound (prefixWord pq N) k <
          (oddWord (prefixWord pq N)).length + 1 := by
        rw [oddWord_prefixWord, length_prefixWord]
        omega
      have hfound := le_two_mul_encode_of_pairContBound_lt hlt_len
      rw [length_prefixWord, oddWord_prefixWord] at hfound
      set t₀ := pairContBound (prefixWord pq N) k
      have ht₀_le : t₀ ≤ n := Nat.lt_succ_iff.mp hlt
      rw [take_prefixWord (sndStream pq) (ht₀_le.trans hn_div)] at hfound
      exact absurd (hreq_all t₀ ht₀_le) (not_lt.mpr hfound)
    refine ⟨N, ?_⟩
    have hn' : ((List.range (n + 1)).filterMap fun t ↦
        let v := fstStream pq
          (Encodable.encode ((prefixWord (sndStream pq) n).take t, k))
        if v = 0 then none else some (v - 1)).head? = some (r k) := by
      simpa [contStep_def] using hn
    exact head?_filterMap_range_of_le hbound_ge (fun t ht ↦ by
      have ht_le : t ≤ n := Nat.lt_succ_iff.mp ht
      have hltN := hreq_all t ht_le
      rw [take_prefixWord (sndStream pq) ht_le, oddWord_prefixWord,
        take_prefixWord (sndStream pq) (ht_le.trans hn_div),
        getD_prefixWord pq hltN, fstStream_apply]) hn'
  · obtain ⟨N, hN⟩ := hall k
    refine ⟨N / 2, ?_⟩
    have hbound_le : pairContBound (prefixWord pq N) k ≤ N / 2 + 1 := by
      simpa [oddWord_prefixWord] using pairContBound_le (prefixWord pq N) k
    have hhead := head?_filterMap_range_of_le hbound_le
      (g₂ := fun t ↦
        let v := fstStream pq
          (Encodable.encode ((prefixWord (sndStream pq) (N / 2)).take t, k))
        if v = 0 then none else some (v - 1))
      (fun t ht ↦ by
        have hltN := two_mul_encode_lt_of_lt_pairContBound ht
        simp only [length_prefixWord] at hltN
        rw [oddWord_prefixWord] at hltN ⊢
        rw [getD_prefixWord pq hltN, fstStream_apply]) hN
    simpa [contStep_def] using hhead

private lemma contStep_eq_getElem?_of_isPrefixMonotone {φ : List ℕ → List ℕ}
    (hφ : IsPrefixMonotone φ) {p : ℕ → ℕ}
    (hp : ∀ (w : List ℕ) (k : ℕ),
      p (Encodable.encode (w, k)) = ((φ w)[k]?.map (· + 1)).getD 0)
    (w : List ℕ) (k : ℕ) :
    contStep p w k = (φ w)[k]? := by
  have hitem : ∀ t : ℕ,
      (let v := p (Encodable.encode (w.take t, k))
       if v = 0 then none else some (v - 1)) = (φ (w.take t))[k]? := by
    intro t
    rw [hp]
    cases (φ (w.take t))[k]? <;> simp
  have hfm : ((List.range (w.length + 1)).filterMap fun t ↦
      let v := p (Encodable.encode (w.take t, k))
      if v = 0 then none else some (v - 1)) =
      (List.range (w.length + 1)).filterMap fun t ↦ (φ (w.take t))[k]? :=
    List.filterMap_congr fun t _ ↦ hitem t
  rw [contStep_def, hfm]
  cases hφw : (φ w)[k]? with
  | none =>
    suffices ((List.range (w.length + 1)).filterMap fun t ↦ (φ (w.take t))[k]?) = [] by
      simp [this]
    rw [List.filterMap_eq_nil_iff]
    intro t _
    cases hφt : (φ (w.take t))[k]? with
    | none => rfl
    | some b =>
      have hw := hφ.getElem?_eq_some (List.take_prefix t w) hφt
      rw [hφw] at hw
      cases hw
  | some b =>
    have hmem : b ∈ (List.range (w.length + 1)).filterMap fun t ↦ (φ (w.take t))[k]? := by
      refine List.mem_filterMap.mpr ⟨w.length, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      simpa using hφw
    obtain ⟨b', hb'⟩ := exists_head?_eq_some_of_mem hmem
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp (List.mem_of_head? hb')
    have hw := hφ.getElem?_eq_some (List.take_prefix t w) ht
    rw [hφw] at hw
    exact (Option.some.inj hw) ▸ hb'

private lemma evalCont_eq_of_isPrefixMonotone {φ : List ℕ → List ℕ}
    (hφ : IsPrefixMonotone φ) {p : ℕ → ℕ}
    (hp : ∀ (w : List ℕ) (k : ℕ),
      p (Encodable.encode (w, k)) = ((φ w)[k]?.map (· + 1)).getD 0) :
    evalCont p = evalWordMachine φ := by
  refine PFun.ext fun q r ↦ ?_
  rw [evalCont_def,
    (isPrefixConsistent_contStep p).mem_evalWordMachine_wordMachineOfStep_iff,
    hφ.mem_evalWordMachine_iff_exists_getElem?]
  simp_rw [contStep_eq_getElem?_of_isPrefixMonotone hφ hp]

/-- Surjectivity of `evalCont`: every Type-2 continuous partial operator on Baire space is coded by
some stream `p : ℕ → ℕ` via `evalCont p`. -/
theorem exists_evalCont_eq {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Continuous F) :
    ∃ p : ℕ → ℕ, evalCont p = F := by
  obtain ⟨φ, hφ, rfl⟩ := isType2Continuous_iff.mp hF
  let p : ℕ → ℕ := fun n ↦
    let wk := Denumerable.ofNat (List ℕ × ℕ) n
    ((φ wk.1)[wk.2]?.map (· + 1)).getD 0
  refine ⟨p, evalCont_eq_of_isPrefixMonotone hφ fun w k ↦ ?_⟩
  dsimp only [p]
  rw [Denumerable.ofNat_encode]

/-- Characterization of Type-2 continuous partial stream operators as the coded operators
`evalCont p` for $p \in \mathbb{N}^\mathbb{N}$. -/
@[grind =]
theorem isType2Continuous_iff_exists_evalCont {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2Continuous F ↔ ∃ p : ℕ → ℕ, evalCont p = F :=
  ⟨exists_evalCont_eq, fun ⟨p, h⟩ ↦ h ▸ isType2Continuous_evalCont p⟩

private def interleaveWords (u w : List ℕ) : List ℕ :=
  (List.range (2 * w.length)).map fun i ↦
    bif i.bodd then w.getD i.div2 0 else u.getD i.div2 0

private lemma interleaveWords_prefixWord (x q : ℕ → ℕ) (L : ℕ) :
    interleaveWords (prefixWord x L) (prefixWord q L) =
      prefixWord (pairStream x q) (2 * L) := by
  refine List.ext_getElem (by simp [interleaveWords]) fun i hi₁ _ ↦ ?_
  simp only [interleaveWords, length_prefixWord, List.length_map, List.length_range] at hi₁ ⊢
  have hdiv : i.div2 < L := by rw [Nat.div2_val]; omega
  rw [List.getElem_map, List.getElem_range, getElem_prefixWord, pairStream_apply]
  cases i.bodd
  · simp only [Bool.cond_false]
    exact getD_prefixWord x hdiv 0
  · simp only [Bool.cond_true]
    exact getD_prefixWord q hdiv 0

private lemma interleaveWords_prefix_of_prefix (x : ℕ → ℕ) {u v : List ℕ} (huv : u <+: v) :
    interleaveWords (prefixWord x u.length) u <+:
      interleaveWords (prefixWord x v.length) v := by
  have hlen : 2 * u.length ≤ 2 * v.length := Nat.mul_le_mul_left 2 huv.length_le
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [interleaveWords, hlen]) fun i hi₁ _ ↦ ?_
  simp only [interleaveWords, List.length_map, List.length_range] at hi₁
  have hdiv_u : i.div2 < u.length := by rw [Nat.div2_val]; omega
  have hdiv_v : i.div2 < v.length := lt_of_lt_of_le hdiv_u huv.length_le
  simp only [interleaveWords, List.getElem_take, List.getElem_map, List.getElem_range]
  cases i.bodd
  · simp only [Bool.cond_false]
    rw [getD_prefixWord x hdiv_u 0, getD_prefixWord x hdiv_v 0]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv_u,
      List.getElem?_eq_getElem hdiv_v, huv.getElem hdiv_u]

/-- Stream-parametric computable currying for `evalCont`: for any Type-2 computable partial
operator `G` on Baire space, there exists a Type-2 computable total map `γ` such that
`evalCont (γ x) q = G (pairStream x q)` for all streams `x` and `q`. -/
theorem exists_isType2Computable_evalCont_curry {G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hG : IsType2Computable G) :
    ∃ γ : (ℕ → ℕ) → (ℕ → ℕ),
      IsType2Computable (fun x ↦ Part.some (γ x)) ∧
        ∀ x q : ℕ → ℕ, evalCont (γ x) q = G (pairStream x q) := by
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hG
  have hinter_prim : Primrec₂ interleaveWords := by
    have hlen : Primrec fun uw : List ℕ × List ℕ ↦ 2 * uw.2.length :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)
    have hitem : Primrec₂ fun (uw : List ℕ × List ℕ) (i : ℕ) ↦
        bif i.bodd then uw.2.getD i.div2 0 else uw.1.getD i.div2 0 :=
      (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_div2.comp Primrec.snd))
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_div2.comp Primrec.snd))).to₂
    exact (Primrec.list_map (Primrec.list_range.comp hlen) hitem).to₂
  let req : List ℕ → ℕ → ℕ := fun _ n ↦ (Denumerable.ofNat (List ℕ × ℕ) n).1.length
  let out : List ℕ → ℕ → ℕ := fun xPref n ↦
    let wk := Denumerable.ofNat (List ℕ × ℕ) n
    ((φ (interleaveWords (xPref.take wk.1.length) wk.1))[wk.2]?.map (· + 1)).getD 0
  have hwk_prim : Primrec fun p : List ℕ × ℕ ↦ Denumerable.ofNat (List ℕ × ℕ) p.2 :=
    (Primrec.ofNat (List ℕ × ℕ)).comp Primrec.snd
  have hreq_comp : Computable₂ req :=
    (Primrec.list_length.comp (Primrec.fst.comp hwk_prim)).to_comp.to₂
  have hout_comp : Computable₂ out := by
    have hget : Computable fun p : List ℕ × ℕ ↦
        let wk := Denumerable.ofNat (List ℕ × ℕ) p.2
        (φ (interleaveWords (p.1.take wk.1.length) wk.1))[wk.2]? :=
      Computable.list_getElem?.comp
        (hφ_comp.comp
          (hinter_prim.to_comp.comp
            (Primrec.list_take.to_comp.comp
              (Primrec.list_length.comp (Primrec.fst.comp hwk_prim)).to_comp
              Computable.fst)
            (Primrec.fst.comp hwk_prim).to_comp))
        (Primrec.snd.comp hwk_prim).to_comp
    exact (Computable.option_getD
      (Computable.option_map hget (Computable.succ.comp Computable.snd).to₂)
      (Computable.const 0)).to₂
  let γ : (ℕ → ℕ) → (ℕ → ℕ) := fun x n ↦ out (prefixWord x (req [] n)) n
  have hγ_comp : IsType2Computable (fun x ↦ Part.some (γ x)) := by
    refine IsType2Computable.of_req_out hreq_comp hout_comp
      (fun _ _ _ _ _ ↦ rfl) (fun u v n huv hle ↦ ?_)
      (fun x n ↦ ⟨req [] n, le_rfl, rfl⟩)
    dsimp only [req, out] at hle ⊢
    rcases huv with ⟨r, rfl⟩
    rw [List.take_append_of_le_length hle]
  refine ⟨γ, hγ_comp, fun x q ↦ ?_⟩
  let φx : List ℕ → List ℕ := fun w ↦ φ (interleaveWords (prefixWord x w.length) w)
  have hφx_mono : IsPrefixMonotone φx := by
    rw [isPrefixMonotone_iff]
    intro u v huv
    exact isPrefixMonotone_iff.mp hφ_mono (interleaveWords_prefix_of_prefix x huv)
  have hγ_eq : evalCont (γ x) = evalWordMachine φx := by
    refine evalCont_eq_of_isPrefixMonotone hφx_mono fun w k ↦ ?_
    dsimp only [γ, req, out, φx]
    rw [Denumerable.ofNat_encode, take_prefixWord x le_rfl]
  rw [hγ_eq]
  refine Part.ext fun r ↦ ?_
  rw [hφx_mono.mem_evalWordMachine_iff_exists_getElem?,
    hφ_mono.mem_evalWordMachine_iff_exists_getElem?]
  refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hall k
    refine ⟨2 * L, ?_⟩
    simpa [φx, interleaveWords_prefixWord] using hL
  · obtain ⟨M, hM⟩ := hall k
    refine ⟨M, ?_⟩
    have hpre : prefixWord (pairStream x q) M <+: prefixWord (pairStream x q) (2 * M) :=
      prefixWord_isPrefix_iff.mpr (by omega)
    simpa [φx, interleaveWords_prefixWord] using hφ_mono.getElem?_eq_some hpre hM

/-- The domain of every Type-2 continuous partial operator on Baire space is a $G_\delta$ subset. -/
theorem isGδ_dom_of_isType2Continuous {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Continuous F) :
    IsGδ {p : ℕ → ℕ | (F p).Dom} := by
  obtain ⟨φ, hφ, rfl⟩ := isType2Continuous_iff.mp hF
  have hdom_eq : {p : ℕ → ℕ | (evalWordMachine φ p).Dom} =
      ⋂ k : ℕ, ⋃ n : ℕ, {p : ℕ → ℕ | k < (φ (prefixWord p n)).length} := by
    ext p
    simp [hφ.evalWordMachine_dom_iff]
  rw [hdom_eq]
  refine IsGδ.iInter_of_isOpen fun k ↦ isOpen_iUnion fun n ↦ isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
  refine Filter.mem_of_superset
    ((PiNat.isOpen_cylinder _ p n).mem_nhds (PiNat.self_mem_cylinder p n)) fun q hq ↦ ?_
  have hpfx : prefixWord q n = prefixWord p n := (prefixWord_eq_iff_cylinder.mpr hq).symm
  simpa [hpfx] using hp

private lemma exists_wordCylinder_subset_of_isOpen {O : Set (ℕ → ℕ)} (hO : IsOpen O)
    {p : ℕ → ℕ} (hp : p ∈ O) :
    ∃ n : ℕ, PiNat.wordCylinder (prefixWord p n) ⊆ O := by
  obtain ⟨_, ⟨x, n, rfl⟩, hpx, hxO⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ ℕ).exists_subset_of_mem_open hp hO
  rw [← PiNat.mem_cylinder_iff_eq.mp hpx] at hxO
  have hp_wc : p ∈ PiNat.wordCylinder (prefixWord p n) :=
    mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp)
  have hcyl_eq : PiNat.cylinder p n = PiNat.wordCylinder (prefixWord p n) := by
    simpa using PiNat.cylinder_eq_wordCylinder hp_wc
  exact ⟨n, hcyl_eq ▸ hxO⟩

private lemma take_prefix_take_of_prefix {β : Type*} {xs ys : List β} (hpre : xs <+: ys)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    xs.take m₁ <+: ys.take m₂ := by
  have hlen := hpre.length_le
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  simp only [List.length_take] at hi₁
  have hi_xs : i < xs.length := lt_of_lt_of_le hi₁ (Nat.min_le_right _ _)
  simp [hpre.getElem hi_xs]

/-- Exact topological characterization of Type-2 continuous partial operators on Baire space: a
partial stream operator `F` is Type-2 continuous if and only if its domain is a $G_\delta$ set in
Baire space and `F` restricts to a continuous map on its domain subtype. -/
theorem isType2Continuous_iff_isGδ_dom_and_continuous {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2Continuous F ↔
      IsGδ {p : ℕ → ℕ | (F p).Dom} ∧
        Continuous (fun p : {p : ℕ → ℕ // (F p).Dom} ↦ (F p).get p.2) := by
  refine ⟨fun hF ↦ ⟨isGδ_dom_of_isType2Continuous hF, hF.continuous_dom⟩, fun ⟨hGδ, hcont⟩ ↦ ?_⟩
  classical
  obtain ⟨U, hU_open, hD_eq⟩ := hGδ.eq_iInter_nat
  obtain ⟨φ₀, hφ₀_mono, hext⟩ :=
    exists_isPrefixMonotone_extending_continuous (D := {p : ℕ → ℕ | (F p).Dom}) hcont
  let gateLen : List ℕ → ℕ := fun w ↦
    (List.range w.length).findIdx fun k ↦ !decide (PiNat.wordCylinder w ⊆ U k)
  have hgate_le : ∀ w : List ℕ, gateLen w ≤ w.length := fun w ↦
    (List.findIdx_le_length (xs := List.range w.length)).trans_eq List.length_range
  have hgate_subset : ∀ {w : List ℕ} {k : ℕ}, k < gateLen w →
      PiNat.wordCylinder w ⊆ U k := by
    intro w k hk
    have hnot := List.not_of_lt_findIdx hk
    simpa using hnot
  have hgate_ge_iff : ∀ {w : List ℕ} {m : ℕ}, m ≤ w.length →
      (m ≤ gateLen w ↔ ∀ k < m, PiNat.wordCylinder w ⊆ U k) := by
    intro w m hm
    refine ⟨fun hle k hk ↦ hgate_subset (lt_of_lt_of_le hk hle), fun hall ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hlt_len : gateLen w < (List.range w.length).length := by
      simp only [List.length_range]; omega
    have hfound := List.findIdx_getElem (w := hlt_len)
    simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hfound
    exact hfound (hall _ hlt)
  have hgate_mono : ∀ {u v : List ℕ}, u <+: v → gateLen u ≤ gateLen v := by
    intro u v huv
    rw [hgate_ge_iff ((hgate_le u).trans huv.length_le)]
    intro k hk
    exact huv.wordCylinder_subset.trans (hgate_subset hk)
  let φ : List ℕ → List ℕ := fun w ↦ (φ₀ w).take (gateLen w)
  have hφ_mono : IsPrefixMonotone φ := by
    rw [isPrefixMonotone_iff]
    intro u v huv
    exact take_prefix_take_of_prefix (isPrefixMonotone_iff.mp hφ₀_mono huv) (hgate_mono huv)
  have hmem_of_mem : ∀ {p q : ℕ → ℕ}, q ∈ F p → q ∈ evalWordMachine φ p := by
    intro p q hq
    have hp : (F p).Dom := Part.dom_iff_mem.mpr ⟨q, hq⟩
    have hq_eq : (F p).get hp = q := Part.get_eq_of_mem hq hp
    have hpU : ∀ k : ℕ, p ∈ U k := by
      have hpI : p ∈ ⋂ k : ℕ, U k := hD_eq ▸ hp
      exact Set.mem_iInter.mp hpI
    have hgate_unb : ∀ m : ℕ, ∃ N : ℕ, m ≤ gateLen (prefixWord p N) := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨N₂, hN₂⟩ := exists_wordCylinder_subset_of_isOpen (hU_open m) (hpU m)
        let N := max (m + 1) (max N₁ N₂)
        have hmN : m + 1 ≤ (prefixWord p N).length := by
          simp only [length_prefixWord]; exact le_max_left _ _
        refine ⟨N, (hgate_ge_iff hmN).mpr fun k hk ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · have hpre : prefixWord p N₁ <+: prefixWord p N :=
            prefixWord_isPrefix_iff.mpr ((le_max_left N₁ N₂).trans (le_max_right _ _))
          exact hpre.wordCylinder_subset.trans (hgate_subset (lt_of_lt_of_le hlt hN₁))
        · have hpre : prefixWord p N₂ <+: prefixWord p N :=
            prefixWord_isPrefix_iff.mpr ((le_max_right N₁ N₂).trans (le_max_right _ _))
          exact hpre.wordCylinder_subset.trans hN₂
    have hq₀ : q ∈ evalWordMachine φ₀ p := hq_eq ▸ hext ⟨p, hp⟩
    refine hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mpr fun k ↦ ?_
    obtain ⟨n₁, hn₁⟩ := hφ₀_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq₀ k
    obtain ⟨n₂, hn₂⟩ := hgate_unb (k + 1)
    let N := max n₁ n₂
    have hk_gate : k < gateLen (prefixWord p N) :=
      lt_of_lt_of_le hn₂ (hgate_mono (prefixWord_isPrefix_iff.mpr (le_max_right n₁ n₂)))
    have hn₁N : (φ₀ (prefixWord p N))[k]? = some (q k) :=
      hφ₀_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left n₁ n₂)) hn₁
    refine ⟨N, ?_⟩
    dsimp only [φ]
    rwa [List.getElem?_take_of_lt hk_gate]
  refine isType2Continuous_iff.mpr ⟨φ, hφ_mono, PFun.ext fun p q ↦ ⟨hmem_of_mem, fun hq ↦ ?_⟩⟩
  have hp : (F p).Dom := by
    have hpI : p ∈ ⋂ k : ℕ, U k := by
      refine Set.mem_iInter.mpr fun k ↦ ?_
      obtain ⟨n, hn⟩ := hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq k
      have hk_len : k < (φ (prefixWord p n)).length := (List.getElem?_eq_some_iff.mp hn).1
      have hk_gate : k < gateLen (prefixWord p n) := by
        dsimp only [φ] at hk_len
        rw [List.length_take] at hk_len
        exact lt_of_lt_of_le hk_len (Nat.min_le_left _ _)
      have hp_wc : p ∈ PiNat.wordCylinder (prefixWord p n) :=
        mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp)
      exact hgate_subset hk_gate hp_wc
    have hpD : p ∈ {p : ℕ → ℕ | (F p).Dom} := hD_eq.symm ▸ hpI
    exact hpD
  have hFp_mem : (F p).get hp ∈ F p := Part.get_mem hp
  have hq_eq : q = (F p).get hp := Part.mem_unique hq (hmem_of_mem hFp_mem)
  exact hq_eq ▸ hFp_mem

end EvalCont

end Papers.arxiv_2402_13163
