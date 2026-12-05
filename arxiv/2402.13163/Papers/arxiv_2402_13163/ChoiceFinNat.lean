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

public import Papers.arxiv_2402_13163.ZeroWitnessAndDis

/-!
# Finite and Natural Choice Problems on Baire Space

This module defines and studies finite choice `choiceFin`, unique finite choice `uniqueChoiceFin`,
natural choice `choiceNat`, unique natural choice `uniqueChoiceNat`, and total natural choice
`totalChoiceNat` on Baire space under standard Lean axioms for Andrews, Lempp, Marcone, Miller, and
Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Unique finite choice equivalence $\mathsf{UC}_k \equiv_{\mathrm{W}} \mathrm{id}$ for $k \ge 1$
  (`weihrauchEquiv_uniqueChoiceFin_idBaire`) and
  $\mathsf{DIS} \le_{\mathrm{sW}} \mathsf{C}_2$
  (`strongWeihrauchReducible_disProblem_choiceFin_two`).
- Unique natural choice strong equivalence
  $\mathsf{UC}_{\mathbb{N}} \equiv_{\mathrm{sW}} \mathsf{C}_{\mathbb{N}}$
  (`strongWeihrauchEquiv_uniqueChoiceNat_choiceNat`).
- Padding-shift fractal operator `choiceNatPadShift`, Lemma 4.12 (`isBaireFractal_totalChoiceNat`,
  `isBaireFractal_choiceNat`), join-irreducibility of `totalChoiceNat` and `choiceNat`,
  $\mathrm{id} <_{\mathrm{W}} \mathsf{C}_{\mathbb{N}}$ (`weihrauchStrictLt_idBaire_choiceNat`),
  and product absorption $\mathsf{DIS} \times \mathsf{C}_{\mathbb{N}} \le_{\mathrm{W}}
  \mathsf{C}_{\mathbb{N}}$ (`weihrauchReducible_disProblem_prod_choiceNat`).

## Main declarations

- `Papers.arxiv_2402_13163.choiceFin`, `Papers.arxiv_2402_13163.uniqueChoiceFin`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_uniqueChoiceFin_idBaire`,
  `Papers.arxiv_2402_13163.strongWeihrauchReducible_disProblem_choiceFin_two`.
- `Papers.arxiv_2402_13163.choiceNat`, `Papers.arxiv_2402_13163.uniqueChoiceNat`,
  `Papers.arxiv_2402_13163.totalChoiceNat`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_uniqueChoiceNat_choiceNat`,
  `Papers.arxiv_2402_13163.choiceNatPadShift`,
  `Papers.arxiv_2402_13163.isBaireFractal_totalChoiceNat`,
  `Papers.arxiv_2402_13163.isBaireFractal_choiceNat`,
  `Papers.arxiv_2402_13163.weihrauchStrictLt_idBaire_choiceNat`,
  `Papers.arxiv_2402_13163.weihrauchReducible_disProblem_prod_choiceNat`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 2 (lines 344–368): $\mathsf{C}_k$, $\mathsf{UC}_k \equiv_{\mathrm{W}} \mathrm{id}$,
    $\mathsf{C}_{\mathbb{N}}$, and $\mathsf{UC}_{\mathbb{N}} \equiv_{\mathrm{sW}}
    \mathsf{C}_{\mathbb{N}}$.
  - Section 3 (lines 1175–1176) and Section 4 (lines 1209–1210, 1648–1663, 1697–1700):
    $\mathsf{DIS} \le_{\mathrm{sW}} \mathsf{C}_2$, $\mathsf{DIS} \times \mathsf{C}_{\mathbb{N}}
    \le_{\mathrm{W}} \mathsf{C}_{\mathbb{N}}$, Lemma 4.12 (`\thlabel{thm:TCN_fractal}`), and
    fractality of $\mathsf{C}_{\mathbb{N}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section ChoiceFin

/-- Finite choice problem $\mathsf{C}_k$: given $p \in (k+1)^\mathbb{N}$ missing some
$n + 1$ ($n < k$), output $q$ with $q(0) < k$ and $q(0) + 1 \notin \mathrm{range}(p)$. -/
def choiceFin (k : ℕ) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∀ i : ℕ, p i ≤ k) ∧ q 0 < k ∧ q 0 + 1 ∉ Set.range p}⟩
/-- Definitional equality for `choiceFin`. -/
theorem choiceFin_def (k : ℕ) : choiceFin k = ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | (∀ i : ℕ, p i ≤ k) ∧ q 0 < k ∧ q 0 + 1 ∉ Set.range p}⟩ := by rfl
/-- Input representation of `choiceFin k`. -/
@[simp, grind =] theorem choiceFin_ρX (k : ℕ) :
    (choiceFin k).ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `choiceFin k`. -/
@[simp, grind =] theorem choiceFin_ρY (k : ℕ) :
    (choiceFin k).ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `choiceFin k`. -/
@[simp, grind =] theorem toBaire_choiceFin (k : ℕ) : (choiceFin k).toBaire = choiceFin k :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `(choiceFin k).toMultifunction`. -/
@[simp, grind =] theorem mem_choiceFin_toMultifunction_iff {k : ℕ} {p q : ℕ → ℕ} :
    q ∈ (choiceFin k).toMultifunction p ↔
      (∀ i : ℕ, p i ≤ k) ∧ q 0 < k ∧ q 0 + 1 ∉ Set.range p := by simp [choiceFin]
/-- Domain characterization for `choiceFin k`. -/
theorem mem_choiceFin_dom_iff {k : ℕ} {p : ℕ → ℕ} :
    p ∈ (choiceFin k).dom ↔ (∀ i : ℕ, p i ≤ k) ∧ ∃ n < k, n + 1 ∉ Set.range p := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_choiceFin_toMultifunction_iff]
  exact ⟨fun ⟨q, hp, hq0, hqn⟩ ↦ ⟨hp, q 0, hq0, hqn⟩,
    fun ⟨hp, n, hn, hnr⟩ ↦ ⟨fun _ ↦ n, hp, hn, hnr⟩⟩

/-- Unique finite choice problem $\mathsf{UC}_k$: restriction of $\mathsf{C}_k$ to inputs
having a unique unenumerated $n < k$. -/
def uniqueChoiceFin (k : ℕ) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∀ i : ℕ, p i ≤ k) ∧
    (∃! n : ℕ, n < k ∧ n + 1 ∉ Set.range p) ∧ q 0 < k ∧ q 0 + 1 ∉ Set.range p}⟩
/-- Definitional equality for `uniqueChoiceFin`. -/
theorem uniqueChoiceFin_def (k : ℕ) : uniqueChoiceFin k = ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | (∀ i : ℕ, p i ≤ k) ∧ (∃! n : ℕ, n < k ∧ n + 1 ∉ Set.range p) ∧
      q 0 < k ∧ q 0 + 1 ∉ Set.range p}⟩ := by rfl
/-- Input representation of `uniqueChoiceFin k`. -/
@[simp, grind =] theorem uniqueChoiceFin_ρX (k : ℕ) :
    (uniqueChoiceFin k).ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `uniqueChoiceFin k`. -/
@[simp, grind =] theorem uniqueChoiceFin_ρY (k : ℕ) :
    (uniqueChoiceFin k).ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `uniqueChoiceFin k`. -/
@[simp, grind =] theorem toBaire_uniqueChoiceFin (k : ℕ) :
    (uniqueChoiceFin k).toBaire = uniqueChoiceFin k := toBaire_ofBaireMulti _
/-- Membership characterization for `(uniqueChoiceFin k).toMultifunction`. -/
@[simp, grind =] theorem mem_uniqueChoiceFin_toMultifunction_iff {k : ℕ} {p q : ℕ → ℕ} :
    q ∈ (uniqueChoiceFin k).toMultifunction p ↔ (∀ i : ℕ, p i ≤ k) ∧
      (∃! n : ℕ, n < k ∧ n + 1 ∉ Set.range p) ∧ q 0 < k ∧ q 0 + 1 ∉ Set.range p := by
  simp [uniqueChoiceFin]
/-- Domain characterization for `uniqueChoiceFin k`. -/
theorem mem_uniqueChoiceFin_dom_iff {k : ℕ} {p : ℕ → ℕ} :
    p ∈ (uniqueChoiceFin k).dom ↔
      (∀ i : ℕ, p i ≤ k) ∧ ∃! n : ℕ, n < k ∧ n + 1 ∉ Set.range p := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_uniqueChoiceFin_toMultifunction_iff]
  exact ⟨fun ⟨_, hp, hu, _⟩ ↦ ⟨hp, hu⟩,
    fun ⟨hp, n, ⟨hn, hnr⟩, hu⟩ ↦ ⟨fun _ ↦ n, hp, ⟨n, ⟨hn, hnr⟩, hu⟩, hn, hnr⟩⟩

/-- For $k \ge 1$, unique finite choice is Weihrauch equivalent to
$\mathrm{id}_{\mathbb{N}^\mathbb{N}}$: $\mathsf{UC}_k \equiv_{\mathrm{W}}
\mathrm{id}_{\mathbb{N}^\mathbb{N}}$. -/
theorem weihrauchEquiv_uniqueChoiceFin_idBaire {k : ℕ} (hk : 1 ≤ k) :
    WeihrauchEquiv (uniqueChoiceFin k) Problem.idBaire := by
  classical
  refine ⟨?_, ?_⟩
  · let miss (w : List ℕ) : List ℕ :=
      (List.range k).filter fun n ↦ !w.any fun y ↦ decide (y = n + 1)
    let step (w : List ℕ) (_ : ℕ) : Option ℕ :=
      bif decide ((miss w).length = 1) then (miss w).head? else none
    have hm_iff : ∀ w n, n ∈ miss w ↔ n < k ∧ n + 1 ∉ w := fun w n ↦ by
      simp only [miss, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
        decide_eq_true_eq]
      exact and_congr_right fun _ ↦
        ⟨fun h hm ↦ h _ hm rfl, fun h x hx ↦ by rintro rfl; exact h hx⟩
    have hm : Computable miss := computable_list_filter (Computable.const (List.range k))
      (computable_not.comp (computable_list_any Computable.fst (computable_eq.comp Computable.snd
        (Computable.succ.comp (Computable.snd.comp Computable.fst))).to₂)).to₂
    have hstep : Computable₂ step := (Computable.cond
      (computable_eq.comp (Computable.list_length.comp hm) (Computable.const 1))
      (computable_list_head?.comp hm) (Computable.const none)).comp Computable.fst |>.to₂
    refine weihrauchReducible_idBaire_of_firstPrefixStage (uniqueChoiceFin_ρX k)
      (uniqueChoiceFin_ρY k) hstep fun p hp ↦ ?_
    obtain ⟨hp_le, n₀, ⟨hn₀_lt, hn₀_out⟩, hn₀_uniq⟩ := mem_uniqueChoiceFin_dom_iff.mp hp
    have hmem_pw : ∀ {m z : ℕ}, z ∈ prefixWord p m → ∃ i : ℕ, p i = z := fun {m z} hz ↦
      let ⟨i, _, hg⟩ := List.mem_iff_getElem.mp hz; ⟨i, getElem_prefixWord p m i _ ▸ hg⟩
    let witness (n : ℕ) : ℕ := if h : ∃ i, p i = n + 1 then Nat.find h + 1 else 0
    let M : ℕ := ((Finset.range k).erase n₀).sup witness
    have hmissM : miss (prefixWord p M) = [n₀] := by
      have hsub : ∀ n : ℕ, n ∈ miss (prefixWord p M) ↔ n = n₀ := fun n ↦ by
        rw [hm_iff]
        refine ⟨fun ⟨hn, hnw⟩ ↦ by_contra fun hne ↦ ?_,
          fun h ↦ h ▸ ⟨hn₀_lt, fun hm ↦ hn₀_out (hmem_pw hm)⟩⟩
        have hex : ∃ i, p i = n + 1 := by_contra fun hno ↦ hne (hn₀_uniq n ⟨hn, hno⟩)
        have hle : witness n ≤ M := Finset.le_sup (Finset.mem_erase.mpr
          ⟨hne, Finset.mem_range.mpr hn⟩)
        have hi : Nat.find hex < (prefixWord p M).length := by
          rw [length_prefixWord]; simp only [witness, hex, ↓reduceDIte] at hle; omega
        exact hnw (by
          rw [← Nat.find_spec hex, ← getElem_prefixWord p M _ hi]; exact List.getElem_mem _)
      have hnd : (miss (prefixWord p M)).Nodup := List.nodup_range.filter _
      rcases hl : miss (prefixWord p M) with _ | ⟨a, _ | ⟨b, _⟩⟩
      · exact absurd ((hsub n₀).mpr rfl) (by simp [hl])
      · simp [(hsub a).mp (hl ▸ by simp)]
      · rw [hl] at hsub hnd; simp [(hsub a).mp (by simp), (hsub b).mp (by simp)] at hnd
    refine ⟨fun _ ↦ n₀, mem_uniqueChoiceFin_toMultifunction_iff.mpr
      ⟨hp_le, ⟨n₀, ⟨hn₀_lt, hn₀_out⟩, hn₀_uniq⟩, hn₀_lt, hn₀_out⟩, fun _ ↦ ⟨fun m b hmb ↦ ?_,
      ⟨M, by simp [step, hmissM]⟩⟩⟩
    dsimp only [step] at hmb
    cases hl1 : decide ((miss (prefixWord p m)).length = 1)
    · simp [hl1] at hmb
    · simp only [hl1, Bool.cond_true] at hmb
      have hn₀_m : n₀ ∈ miss (prefixWord p m) :=
        (hm_iff _ _).mpr ⟨hn₀_lt, fun hm ↦ hn₀_out (hmem_pw hm)⟩
      have hl1' := of_decide_eq_true hl1
      rcases hl : miss (prefixWord p m) with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp [hl] at hl1' hmb hn₀_m
      exact hmb.symm.trans hn₀_m.symm
  · let p₀ : ℕ → ℕ := fun i ↦ if i < k - 1 then i + 1 else 0
    have hp₀_real : p₀ ∈ (uniqueChoiceFin k).realizerDom := by
      rw [Problem.mem_realizerDom_iff]; refine ⟨p₀, by simp, ?_⟩
      rw [Problem.dom_eq] at *; rw [← Problem.dom_eq, mem_uniqueChoiceFin_dom_iff]
      refine ⟨fun i ↦ by dsimp [p₀]; split_ifs <;> omega, k - 1, ⟨by omega, ?_⟩, ?_⟩
      · rintro ⟨i, hi⟩; dsimp only [p₀] at hi; split_ifs at hi; omega
      · intro n ⟨hn, hnout⟩; by_contra hne; exact hnout ⟨n, by simp [p₀, show n < k - 1 by omega]⟩
    exact weihrauchReducible_idBaire_of_mem_realizerDom hp₀_real
      (computable_ite_prop (computable_nat_lt.comp Computable.id (Computable.const (k - 1)))
        Computable.succ (Computable.const 0))

/-- Discontinuity problem strongly Weihrauch reduces to binary choice:
$\mathsf{DIS} \le_{\mathrm{sW}} \mathsf{C}_2$. -/
theorem strongWeihrauchReducible_disProblem_choiceFin_two :
    StrongWeihrauchReducible disProblem (choiceFin 2) := by
  have h1 : StrongWeihrauchReducible llpoProblem (choiceFin 2) := by
    let hpFn (p : ℕ → ℕ) (i : ℕ) : ℕ := if p i = 0 then 0 else if i.bodd then 2 else 1
    have hgH : Computable₂ fun (w : List ℕ) (i : ℕ) ↦
        if w.getD i 0 = 0 then 0 else if i.bodd then 2 else 1 :=
      (computable_ite_prop
        (computable_eq.comp (computable_list_getD0.comp Computable.fst Computable.snd)
          (Computable.const 0))
        (Computable.const 0)
        (computable_ite_bool (Computable.nat_bodd.comp Computable.snd)
          (Computable.const 2) (Computable.const 1))).to₂
    refine strongWeihrauchReducible_iff_pointwise.mpr
      ⟨fun p ↦ Part.some (hpFn p), fun q ↦ Part.some fun _ ↦ q 0,
        isType2Computable_bounded Computable.succ hgH (fun p i ↦ by
          rw [getD_prefixWord p (Nat.lt_succ_self i) 0]),
        isType2Computable_precomp (Computable.const 0), fun p x hxp ⟨b₀, hb₀⟩ ↦ ?_⟩
    obtain rfl : x = p := by simpa using hxp
    have hdom : IsAtMostOneNonzero x := by
      cases b₀ <;> [exact (false_mem_llpoProblem_toMultifunction_iff.mp hb₀).1;
        exact (true_mem_llpoProblem_toMultifunction_iff.mp hb₀).1]
    have hhp_dom : ((choiceFin 2).toMultifunction (hpFn x)).Nonempty := by
      rw [← Multifunction.mem_dom_iff, ← Problem.dom_eq, mem_choiceFin_dom_iff]
      refine ⟨fun i ↦ by dsimp [hpFn]; split_ifs <;> omega, ?_⟩
      by_cases heven : ∀ k : ℕ, x (2 * k) = 0
      · refine ⟨0, by omega, fun ⟨i, hi⟩ ↦ ?_⟩; dsimp only [hpFn] at hi
        by_cases hxi : x i = 0 <;> [simp [hxi] at hi; by_cases hodd : i.bodd = true]
        · simp [hxi, hodd] at hi
        · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k :=
            ⟨i.div2, by have := Nat.bodd_add_div2 i; simp [hodd] at this; omega⟩
          exact hxi (heven k)
      · push Not at heven; obtain ⟨k₀, hk₀⟩ := heven
        refine ⟨1, by omega, fun ⟨i, hi⟩ ↦ ?_⟩; dsimp only [hpFn] at hi
        by_cases hxi : x i = 0 <;> [simp [hxi] at hi; by_cases hodd : i.bodd = true]
        · rw [isAtMostOneNonzero_iff.mp hdom hxi hk₀] at hodd; simp [Nat.bodd_mul] at hodd
        · simp [hxi, hodd] at hi
    refine ⟨hpFn x, Part.mem_some _, hpFn x, by simp, hhp_dom, fun q r hqr hq_rel ↦ ?_⟩
    obtain rfl : r = q := by simpa using hqr
    obtain ⟨-, hq0, hqrange⟩ := mem_choiceFin_toMultifunction_iff.mp hq_rel
    let b : Bool := decide (r 0 = 1)
    have hbr : b ∈ llpoProblem.ρY (fun _ ↦ r 0) := by
      rw [llpoProblem_ρY, Representation.mem_bool_iff]
      rcases (Nat.lt_succ_iff.mp (by omega : r 0 < 2) : r 0 ≤ 1).eq_or_lt with h1 | _
      · exact .inr ⟨by simp [b, h1], h1⟩
      · exact .inl ⟨by simp [b, show r 0 = 0 by omega], by omega⟩
    refine ⟨fun _ ↦ r 0, Part.mem_some _, b, hbr, ?_⟩
    cases hb_val : r 0 with
    | zero =>
      rw [show b = false by simp [b, hb_val]]
      refine false_mem_llpoProblem_toMultifunction_iff.mpr ⟨hdom, fun k ↦ ?_⟩
      by_contra hne; exact hqrange ⟨2 * k, by simp [hb_val, hpFn, hne, Nat.bodd_mul]⟩
    | succ m =>
      have hm1 : m = 0 := by omega
      rw [show b = true by simp [b, hb_val, hm1]]
      refine true_mem_llpoProblem_toMultifunction_iff.mpr ⟨hdom, fun k ↦ ?_⟩
      by_contra hne; exact hqrange ⟨2 * k + 1, by simp [hb_val, hm1, hpFn, hne, Nat.bodd_mul]⟩
  exact strongWeihrauchReducible_disProblem_llpoProblem.trans h1

end ChoiceFin

section ChoiceNat

/-- Natural choice problem $\mathsf{C}_{\mathbb{N}}$: given $p : \mathbb{N} \to \mathbb{N}$
missing some $n + 1$, output $q$ with $q(0) + 1 \notin \mathrm{range}(p)$. -/
def choiceNat : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | q 0 + 1 ∉ Set.range p}⟩
/-- Definitional equality for `choiceNat`. -/
theorem choiceNat_def :
    choiceNat = ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | q 0 + 1 ∉ Set.range p}⟩ := by rfl
/-- Input representation of `choiceNat`. -/
@[simp, grind =] theorem choiceNat_ρX : choiceNat.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `choiceNat`. -/
@[simp, grind =] theorem choiceNat_ρY : choiceNat.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `choiceNat`. -/
@[simp, grind =] theorem toBaire_choiceNat : choiceNat.toBaire = choiceNat :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `choiceNat.toMultifunction`. -/
@[simp, grind =] theorem mem_choiceNat_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ choiceNat.toMultifunction p ↔ q 0 + 1 ∉ Set.range p := by simp [choiceNat]
/-- Domain characterization for `choiceNat`. -/
theorem mem_choiceNat_dom_iff {p : ℕ → ℕ} :
    p ∈ choiceNat.dom ↔ ∃ n : ℕ, n + 1 ∉ Set.range p := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_choiceNat_toMultifunction_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q 0, hq⟩, fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩⟩

/-- Unique natural choice problem $\mathsf{UC}_{\mathbb{N}}$: restriction of
$\mathsf{C}_{\mathbb{N}}$ to inputs with a unique unenumerated code
$n + 1 \notin \mathrm{range}(p)$. -/
def uniqueChoiceNat : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | (∃! n : ℕ, n + 1 ∉ Set.range p) ∧ q 0 + 1 ∉ Set.range p}⟩
/-- Definitional equality for `uniqueChoiceNat`. -/
theorem uniqueChoiceNat_def : uniqueChoiceNat = ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | (∃! n : ℕ, n + 1 ∉ Set.range p) ∧ q 0 + 1 ∉ Set.range p}⟩ := by rfl
/-- Input representation of `uniqueChoiceNat`. -/
@[simp, grind =] theorem uniqueChoiceNat_ρX :
    uniqueChoiceNat.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `uniqueChoiceNat`. -/
@[simp, grind =] theorem uniqueChoiceNat_ρY :
    uniqueChoiceNat.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `uniqueChoiceNat`. -/
@[simp, grind =] theorem toBaire_uniqueChoiceNat : uniqueChoiceNat.toBaire = uniqueChoiceNat :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `uniqueChoiceNat.toMultifunction`. -/
@[simp, grind =] theorem mem_uniqueChoiceNat_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ uniqueChoiceNat.toMultifunction p ↔
      (∃! n : ℕ, n + 1 ∉ Set.range p) ∧ q 0 + 1 ∉ Set.range p := by simp [uniqueChoiceNat]
/-- Domain characterization for `uniqueChoiceNat`. -/
theorem mem_uniqueChoiceNat_dom_iff {p : ℕ → ℕ} :
    p ∈ uniqueChoiceNat.dom ↔ ∃! n : ℕ, n + 1 ∉ Set.range p := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_uniqueChoiceNat_toMultifunction_iff]
  exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun ⟨n, hn, hu⟩ ↦ ⟨fun _ ↦ n, ⟨n, hn, hu⟩, hn⟩⟩

/-- Total natural choice problem
$\mathsf{TC}_{\mathbb{N}} := \mathsf{T}(\mathsf{C}_{\mathbb{N}})$. -/
def totalChoiceNat : Problem (ℕ → ℕ) (ℕ → ℕ) := totalize choiceNat
/-- Definitional equality for `totalChoiceNat`. -/
theorem totalChoiceNat_def : totalChoiceNat = totalize choiceNat := by rfl
/-- Input representation of `totalChoiceNat`. -/
@[simp, grind =] theorem totalChoiceNat_ρX : totalChoiceNat.ρX = Representation.idBaire :=
  (totalize_ρX choiceNat).trans choiceNat_ρX
/-- Output representation of `totalChoiceNat`. -/
@[simp, grind =] theorem totalChoiceNat_ρY : totalChoiceNat.ρY = Representation.idBaire :=
  (totalize_ρY choiceNat).trans choiceNat_ρY
/-- Baire reflection fixes `totalChoiceNat`. -/
@[simp, grind =] theorem toBaire_totalChoiceNat : totalChoiceNat.toBaire = totalChoiceNat :=
  toBaire_eq_self totalChoiceNat_ρX totalChoiceNat_ρY
/-- Membership characterization for `totalChoiceNat.toMultifunction`. -/
@[grind =] theorem mem_totalChoiceNat_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ totalChoiceNat.toMultifunction p ↔
      ((∃ n : ℕ, n + 1 ∉ Set.range p) → q 0 + 1 ∉ Set.range p) := by
  rw [totalChoiceNat_def, mem_totalize_toMultifunction_iff, mem_choiceNat_dom_iff,
    mem_choiceNat_toMultifunction_iff]
/-- Multi-function domain of `totalChoiceNat` is `Set.univ`. -/
@[simp, grind =] theorem totalChoiceNat_toMultifunction_dom :
    totalChoiceNat.toMultifunction.dom = Set.univ := totalize_toMultifunction_dom choiceNat
/-- Input domain of `totalChoiceNat` is `Set.univ`. -/
@[grind =] theorem totalChoiceNat_dom : totalChoiceNat.dom = Set.univ := totalize_dom choiceNat
/-- Realizer domain of `totalChoiceNat` is `Set.univ`. -/
@[simp, grind =] theorem totalChoiceNat_realizerDom : totalChoiceNat.realizerDom = Set.univ := by
  rw [totalChoiceNat_def, totalize_realizerDom, choiceNat_ρX, Representation.idBaire_dom]

private def ucNatAllUpTo (w : List ℕ) (n s : ℕ) : Bool :=
  (List.range n).all fun m ↦ (List.range s).any fun t ↦ decide (w[t]? = some (m + 1))

private def ucNatLeastStage (w : List ℕ) (n s : ℕ) : Bool :=
  ucNatAllUpTo w n s && (List.range s).all fun s' ↦ !ucNatAllUpTo w n s'

private def ucNatStep (w : List ℕ) (idx : ℕ) : ℕ :=
  let c := idx.unpair.1; let n := c.unpair.1; let s := c.unpair.2; let t := idx.unpair.2
  if !ucNatLeastStage w n s || decide (w[t]? = some (n + 1)) then c + 1 else 0

private lemma ucNatAllUpTo_prefixWord (p : ℕ → ℕ) {n s N : ℕ} (hsN : s ≤ N) :
    ucNatAllUpTo (prefixWord p N) n s = true ↔ ∀ m < n, ∃ t < s, p t = m + 1 := by
  simp only [ucNatAllUpTo, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact forall₂_congr fun m _ ↦ exists_congr fun t ↦
    and_congr_right fun ht ↦ by rw [getElem?_prefixWord p (by omega)]; simp

/-- Unique natural choice is strongly Weihrauch equivalent to natural choice:
$\mathsf{UC}_{\mathbb{N}} \equiv_{\mathrm{sW}} \mathsf{C}_{\mathbb{N}}$. -/
theorem strongWeihrauchEquiv_uniqueChoiceNat_choiceNat :
    StrongWeihrauchEquiv uniqueChoiceNat choiceNat := by
  classical
  refine ⟨strong_baire_of_total uniqueChoiceNat_ρX uniqueChoiceNat_ρY choiceNat_ρX choiceNat_ρY
      IsType2Computable.id IsType2Computable.id
      fun p hp ↦ ⟨mem_choiceNat_dom_iff.mpr
        (let ⟨n, hn, _⟩ := mem_uniqueChoiceNat_dom_iff.mp hp; ⟨n, hn⟩),
        fun q hq ↦ mem_uniqueChoiceNat_toMultifunction_iff.mpr
          ⟨mem_uniqueChoiceNat_dom_iff.mp hp, mem_choiceNat_toMultifunction_iff.mp hq⟩⟩, ?_⟩
  let bound (idx : ℕ) : ℕ := max idx.unpair.1.unpair.2 (idx.unpair.2 + 1)
  have hbound : Computable bound := computable_nat_max.comp
    (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
    (Computable.succ.comp (Computable.snd.comp Computable.unpair))
  have hall_p : Computable fun a : (List ℕ × ℕ) × ℕ ↦ ucNatAllUpTo a.1.1 a.1.2 a.2 :=
    computable_list_all (computable_list_range.comp (Computable.snd.comp Computable.fst))
      (computable_list_any (computable_list_range.comp (Computable.snd.comp Computable.fst))
        (computable_eq.comp (Computable.list_getElem?.comp
          (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          Computable.snd)
          (Computable.option_some.comp (Computable.succ.comp
            (Computable.snd.comp Computable.fst)))).to₂).to₂
  have hleast_p : Computable fun a : (List ℕ × ℕ) × ℕ ↦ ucNatLeastStage a.1.1 a.1.2 a.2 :=
    computable_and.comp hall_p (computable_list_all (computable_list_range.comp Computable.snd)
      (computable_not.comp
        (hall_p.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))).to₂)
  have hstep_p : Computable₂ ucNatStep :=
    have hc := Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hn := Computable.fst.comp (Computable.unpair.comp hc)
    have hs := Computable.snd.comp (Computable.unpair.comp hc)
    (computable_ite_bool (computable_or.comp
        (computable_not.comp (hleast_p.comp ((Computable.fst.pair hn).pair hs)))
        (computable_eq.comp (Computable.list_getElem?.comp Computable.fst
            (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
          (Computable.option_some.comp (Computable.succ.comp hn))))
      (Computable.succ.comp hc) (Computable.const 0)).to₂
  let H (p : ℕ → ℕ) (idx : ℕ) : ℕ := ucNatStep (prefixWord p (bound idx)) idx
  refine strong_baire_of_total choiceNat_ρX choiceNat_ρY uniqueChoiceNat_ρX uniqueChoiceNat_ρY
    (isType2Computable_bounded hbound hstep_p (fun _ _ ↦ rfl))
    (isType2Computable_constCoord (Computable.fst.comp Computable.unpair) 0) fun p hp ↦ ?_
  have hex := mem_choiceNat_dom_iff.mp hp; let n₀ := Nat.find hex
  have hn₀_spec : n₀ + 1 ∉ Set.range p := Nat.find_spec hex
  have hn₀_min : ∀ m < n₀, m + 1 ∈ Set.range p :=
    fun m hm ↦ by_contra fun h ↦ Nat.find_min hex hm h
  let P (s : ℕ) : Prop := ∀ m < n₀, ∃ t < s, p t = m + 1
  have hP_ex : ∃ s, P s := by
    choose f hf using hn₀_min
    exact ⟨(Finset.range n₀).sup (fun m ↦ if hm : m < n₀ then f m hm + 1 else 0),
      fun m hm ↦ ⟨f m hm, lt_of_lt_of_le (Nat.lt_succ_self _)
        ((Finset.le_sup (f := fun m ↦ if hm : m < n₀ then f m hm + 1 else 0)
          (Finset.mem_range.mpr hm)).trans_eq' (by simp [hm])), hf m hm⟩⟩
  let s₀ := Nat.find hP_ex; let c₀ := Nat.pair n₀ s₀
  have hleast_pw : ∀ {n s N : ℕ}, s ≤ N → (ucNatLeastStage (prefixWord p N) n s = true ↔
      (∀ m < n, ∃ t < s, p t = m + 1) ∧ ∀ s' < s, ¬ ∀ m < n, ∃ t < s', p t = m + 1) :=
    fun {n s N} hsN ↦ by
      simp only [ucNatLeastStage, Bool.and_eq_true, ucNatAllUpTo_prefixWord p hsN,
        List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff]
      exact and_congr_right fun _ ↦
        forall₂_congr fun s' hs' ↦ not_congr (ucNatAllUpTo_prefixWord p (by omega))
  have hH_iff : ∀ c : ℕ, c + 1 ∈ Set.range (H p) ↔
      ¬ ((∀ m < c.unpair.1, ∃ t < c.unpair.2, p t = m + 1) ∧
          (∀ s' < c.unpair.2, ¬ ∀ m < c.unpair.1, ∃ t < s', p t = m + 1)) ∨
        c.unpair.1 + 1 ∈ Set.range p := fun c ↦ by
    have hval : ∀ t, H p (Nat.pair c t) = c + 1 ↔
        ¬ ((∀ m < c.unpair.1, ∃ j < c.unpair.2, p j = m + 1) ∧
            (∀ s' < c.unpair.2, ¬ ∀ m < c.unpair.1, ∃ j < s', p j = m + 1)) ∨
          p t = c.unpair.1 + 1 := fun t ↦ by
      dsimp only [H, ucNatStep]
      have htb : t < bound (Nat.pair c t) := by simp [bound]
      have hsb : c.unpair.2 ≤ bound (Nat.pair c t) := by simp [bound]
      simp only [Nat.unpair_pair, getElem?_prefixWord p htb]
      have hiff := hleast_pw (n := c.unpair.1) hsb
      cases hl : ucNatLeastStage (prefixWord p (bound (Nat.pair c t))) c.unpair.1 c.unpair.2
      · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, true_iff]
        exact .inl fun h ↦ by have ht := hiff.mpr h; rw [hl] at ht; cases ht
      · simp only [Bool.not_true, Bool.false_or, Option.some.injEq]
        by_cases hpt : p t = c.unpair.1 + 1
        · simp [hpt]
        · simp only [decide_eq_false hpt, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h ↦ by omega,
            fun h ↦ h.elim (fun hno ↦ absurd (hiff.mp hl) hno) fun ht ↦ absurd ht hpt⟩
    refine ⟨fun ⟨idx, hidx⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨Nat.pair c 0, (hval 0).mpr (.inl h)⟩)
      fun ⟨t, ht⟩ ↦ ⟨Nat.pair c t, (hval t).mpr (.inr ht)⟩⟩
    have hc_eq : idx.unpair.1 = c := by
      dsimp only [H, ucNatStep] at hidx; split_ifs at hidx; omega
    exact ((hval idx.unpair.2).mp ((hc_eq ▸ Nat.pair_unpair idx).symm ▸ hidx)).imp id
      fun ht ↦ ⟨idx.unpair.2, ht⟩
  have hc₀_out : c₀ + 1 ∉ Set.range (H p) := by
    rw [hH_iff]; push Not; simp only [c₀, Nat.unpair_pair]
    exact ⟨⟨Nat.find_spec hP_ex, fun s' hs' ↦ by simpa [P] using Nat.find_min hP_ex hs'⟩,
      hn₀_spec⟩
  have huniq : ∀ c : ℕ, c + 1 ∉ Set.range (H p) → c = c₀ := fun c hc ↦ by
    rw [hH_iff] at hc; push Not at hc; obtain ⟨⟨hcov, hmin⟩, hnout⟩ := hc
    have hn_eq : c.unpair.1 = n₀ := by
      rcases lt_trichotomy c.unpair.1 n₀ with hlt | heq | hgt
      · exact absurd (hn₀_min _ hlt) hnout
      · exact heq
      · exact absurd (hcov n₀ hgt) (by push Not; intro j _ h; exact hn₀_spec ⟨j, h⟩)
    have hs_eq : c.unpair.2 = s₀ := by
      rcases lt_or_eq_of_le (Nat.find_le (p := P) fun m hm ↦ hcov m (hn_eq ▸ hm)) with hlt | heq
      · obtain ⟨m, hm, hall⟩ := hmin s₀ hlt
        obtain ⟨t, ht, hpt⟩ := Nat.find_spec hP_ex m (hn_eq ▸ hm); exact absurd hpt (hall t ht)
      · exact heq.symm
    have hp_eq := Nat.pair_unpair c; rw [hn_eq, hs_eq] at hp_eq; exact hp_eq.symm
  refine ⟨mem_uniqueChoiceNat_dom_iff.mpr ⟨c₀, hc₀_out, huniq⟩, fun q hq ↦ ?_⟩
  have hq0_eq : (q 0).unpair.1 = n₀ := by
    rw [huniq (q 0) (mem_uniqueChoiceNat_toMultifunction_iff.mp hq).2]; simp [c₀]
  exact mem_choiceNat_toMultifunction_iff.mpr (by simpa [hq0_eq] using hn₀_spec)

/-- Unique natural choice is Weihrauch equivalent to natural choice:
$\mathsf{UC}_{\mathbb{N}} \equiv_{\mathrm{W}} \mathsf{C}_{\mathbb{N}}$. -/
theorem weihrauchEquiv_uniqueChoiceNat_choiceNat : WeihrauchEquiv uniqueChoiceNat choiceNat :=
  strongWeihrauchEquiv_uniqueChoiceNat_choiceNat.weihrauchEquiv

/-- Padding-and-shift transform inserting `σ`, enumerating `{1, ..., listMaxNat σ}`, and shifting
positive values of `p` above `listMaxNat σ`. -/
def choiceNatPadShift (σ : List ℕ) (p : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < σ.length then σ.getD k 0
  else if k < σ.length + listMaxNat σ then (k - σ.length) + 1
  else if p (k - (σ.length + listMaxNat σ)) = 0 then 0
  else p (k - (σ.length + listMaxNat σ)) + listMaxNat σ

/-- `choiceNatPadShift σ` is Type-2 computable. -/
lemma isType2Computable_choiceNatPadShift (σ : List ℕ) :
    IsType2Computable (fun p ↦ Part.some (choiceNatPadShift σ p)) :=
  let m := listMaxNat σ
  have hv := computable_list_getD0.comp Computable.fst
    (computable_nat_sub.comp Computable.snd (Computable.const (σ.length + m)))
  isType2Computable_bounded Computable.succ
    (computable_ite_prop (computable_nat_lt.comp Computable.snd (Computable.const σ.length))
      (computable_list_getD0.comp (Computable.const σ) Computable.snd)
      (computable_ite_prop (computable_nat_lt.comp Computable.snd (Computable.const (σ.length + m)))
        (Computable.succ.comp (computable_nat_sub.comp Computable.snd (Computable.const σ.length)))
        (computable_ite_prop (computable_eq.comp hv (Computable.const 0)) (Computable.const 0)
          (computable_nat_add.comp hv (Computable.const m))))).to₂
    fun p k ↦ by
      dsimp only [choiceNatPadShift]
      rw [getD_prefixWord p (by omega : k - (σ.length + m) < k + 1) 0]

/-- `choiceNatPadShift σ p` avoids `n + listMaxNat σ + 1` whenever `p` avoids `n + 1`. -/
lemma choiceNatPadShift_nmem_of_nmem (σ : List ℕ) {p : ℕ → ℕ} {n : ℕ}
    (hn : n + 1 ∉ Set.range p) :
    n + listMaxNat σ + 1 ∉ Set.range (choiceNatPadShift σ p) := by
  rintro ⟨k, hk⟩; dsimp only [choiceNatPadShift] at hk
  rcases lt_or_ge k σ.length with h1 | h1
  · have hle : σ.getD k 0 ≤ listMaxNat σ := listMaxNat_le (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; exact List.getElem_mem _)
    simp only [h1, ↓reduceIte] at hk; omega
  · rcases lt_or_ge k (σ.length + listMaxNat σ) with h2 | h2
    · simp only [not_lt_of_ge h1, ↓reduceIte, h2] at hk; omega
    · simp only [not_lt_of_ge h1, ↓reduceIte, not_lt_of_ge h2] at hk
      by_cases h0 : p (k - (σ.length + listMaxNat σ)) = 0
      · simp [h0] at hk
      · simp only [h0, ↓reduceIte] at hk; exact hn ⟨k - (σ.length + listMaxNat σ), by omega⟩

/-- Recovering an avoided value for `p` from one avoided by `choiceNatPadShift σ p`. -/
lemma choiceNatPadShift_sub_nmem {σ : List ℕ} {p q : ℕ → ℕ}
    (hq : q 0 + 1 ∉ Set.range (choiceNatPadShift σ p)) :
    (q 0 - listMaxNat σ) + 1 ∉ Set.range p := by
  have hm_le : listMaxNat σ ≤ q 0 := by_contra fun hlt ↦
    hq ⟨σ.length + q 0, by simp [choiceNatPadShift, show q 0 < listMaxNat σ by omega]⟩
  rintro ⟨i, hi⟩; refine hq ⟨σ.length + listMaxNat σ + i, ?_⟩
  dsimp only [choiceNatPadShift]; rw [Nat.add_sub_cancel_left]; split_ifs <;> omega

/-- `choiceNatPadShift σ p` lies in `PiNat.wordCylinder σ`. -/
lemma choiceNatPadShift_mem_wordCylinder (σ : List ℕ) (p : ℕ → ℕ) :
    choiceNatPadShift σ p ∈ PiNat.wordCylinder σ :=
  PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
    simp [choiceNatPadShift, hi, List.getD_eq_getElem?_getD]

private lemma isBaireFractal_choiceNat_aux {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hne : f.dom.Nonempty)
    (hstep : ∀ σ p, p ∈ f.dom → choiceNatPadShift σ p ∈ f.dom ∧
      ∀ q ∈ f.toMultifunction (choiceNatPadShift σ p),
        (fun _ ↦ q 0 - listMaxNat σ) ∈ f.toMultifunction p) : IsBaireFractal f :=
  isBaireFractal_iff.mpr ⟨hne, fun σ ↦
    ⟨(strong_baire_of_total hfX hfY (restrictDom_ρX f _ |>.trans hfX)
      (restrictDom_ρY f _ |>.trans hfY) (isType2Computable_choiceNatPadShift σ)
      (isType2Computable_constCoord
        (computable_nat_sub.comp Computable.id (Computable.const (listMaxNat σ))) 0)
      fun p hp ↦
        let ⟨y, hy⟩ := (hstep σ p hp).1
        ⟨⟨y, mem_restrictDom_toMultifunction_iff.mpr
          ⟨choiceNatPadShift_mem_wordCylinder σ p, hy⟩⟩,
        fun q hq ↦ (hstep σ p hp).2 q
          (mem_restrictDom_toMultifunction_iff.mp hq).2⟩).weihrauchReducible,
      weihrauchReducible_restrictDom f _⟩⟩

/-- **Lemma 4.12** (`thm:TCN_fractal`, `jump.tex:1648-1663`): `totalChoiceNat` is a Baire-space
fractal. -/
theorem isBaireFractal_totalChoiceNat : IsBaireFractal totalChoiceNat :=
  isBaireFractal_choiceNat_aux totalChoiceNat_ρX totalChoiceNat_ρY
    ⟨fun _ ↦ 0, by rw [totalChoiceNat_dom]; trivial⟩
    fun σ p _ ↦ ⟨by rw [totalChoiceNat_dom]; trivial, fun q hq ↦
      mem_totalChoiceNat_toMultifunction_iff.mpr fun ⟨n₀, hn₀⟩ ↦
        choiceNatPadShift_sub_nmem (mem_totalChoiceNat_toMultifunction_iff.mp hq
          ⟨n₀ + listMaxNat σ, choiceNatPadShift_nmem_of_nmem σ hn₀⟩)⟩

/-- `choiceNat` is a Baire-space fractal (`jump.tex:1697-1700`). -/
theorem isBaireFractal_choiceNat : IsBaireFractal choiceNat :=
  isBaireFractal_choiceNat_aux choiceNat_ρX choiceNat_ρY
    ⟨fun _ ↦ 0, mem_choiceNat_dom_iff.mpr ⟨0, fun ⟨_, h⟩ ↦ by simp at h⟩⟩
    fun σ p hp ↦ let ⟨n₀, hn₀⟩ := mem_choiceNat_dom_iff.mp hp
      ⟨mem_choiceNat_dom_iff.mpr ⟨n₀ + listMaxNat σ, choiceNatPadShift_nmem_of_nmem σ hn₀⟩,
        fun q hq ↦ mem_choiceNat_toMultifunction_iff.mpr
          (choiceNatPadShift_sub_nmem (mem_choiceNat_toMultifunction_iff.mp hq))⟩

/-- `totalChoiceNat` is a join-irreducible problem. -/
theorem isJoinIrreducibleProblem_totalChoiceNat : IsJoinIrreducibleProblem totalChoiceNat :=
  isBaireFractal_totalChoiceNat.isJoinIrreducibleProblem totalChoiceNat_ρX

/-- `choiceNat` is a join-irreducible problem. -/
theorem isJoinIrreducibleProblem_choiceNat : IsJoinIrreducibleProblem choiceNat :=
  isBaireFractal_choiceNat.isJoinIrreducibleProblem choiceNat_ρX

/-- Strict Weihrauch separation $\mathrm{id}_{\mathbb{N}^\mathbb{N}} <_{\mathrm{W}}
\mathsf{C}_{\mathbb{N}}$. -/
theorem weihrauchStrictLt_idBaire_choiceNat : WeihrauchStrictLt Problem.idBaire choiceNat := by
  have hz_real : (fun _ : ℕ ↦ 0) ∈ choiceNat.realizerDom := by
    rw [Problem.mem_realizerDom_iff]; exact ⟨fun _ ↦ 0, by simp, ⟨fun _ ↦ 0, by simp⟩⟩
  refine ⟨weihrauchReducible_idBaire_of_mem_realizerDom hz_real (Computable.const 0),
    fun hred ↦ ?_⟩
  obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp hred
  obtain ⟨e₀, he₀⟩ := exists_evalType2_eq hcR
  let stStream (e s : ℕ) : ℕ := stutterZeroStream e (fun _ ↦ 0) s
  have hst : Computable₂ stStream :=
    (((Primrec.list_getD 0).to_comp.comp
      (computable_wordMachineType2.comp Computable.fst ((computable_prefixWord
        (Computable.const 0)).comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))).of_eq
      (g := fun es : ℕ × ℕ ↦ stStream es.1 es.2)
      fun ⟨e, s⟩ ↦ by simp [stStream, stutterZeroStream_apply]).to₂
  have hpw : Computable fun es : ℕ × ℕ ↦ prefixWord (stStream es.1) es.2 :=
    (Computable.nat_rec Computable.snd (Computable.const []) (Computable.list_concat.comp
      (Computable.snd.comp Computable.snd) (hst.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).to₂).of_eq fun ⟨e, s⟩ ↦ by
      dsimp only; induction s with
      | zero => exact (prefixWord_zero _).symm | succ s ih => rw [prefixWord_succ, ← ih]
  let stepFn (e s : ℕ) : ℕ :=
    Option.casesOn ((wordMachineType2 e₀ (prefixWord (stStream e) s))[0]?) 0 (· + 1)
  have hstep_comp : Computable₂ stepFn := (Computable.option_casesOn
    (Computable.list_getElem?.comp (computable_wordMachineType2.comp (Computable.const e₀) hpw)
      (Computable.const 0)) (Computable.const 0) (Computable.succ.comp Computable.snd).to₂).to₂
  obtain ⟨e₁, he₁⟩ := exists_fixed_point_evalType2 (F := fun e _ ↦ Part.some (stepFn e))
    ⟨fun x ↦ Part.some (stepFn (x 0)), isType2Computable_apply_zero hstep_comp, fun _ _ ↦ by simp⟩
  let p₁ : ℕ → ℕ := stStream e₁
  have hrange_eq : ∀ m : ℕ, m + 1 ∈ Set.range p₁ ↔ m + 1 ∈ Set.range (stepFn e₁) :=
    mem_range_stutterZeroStream_succ_iff_of_mem_evalType2 (by rw [he₁]; exact Part.mem_some _)
  have hconst_nz : ∀ s₁ s₂ m₁ m₂ : ℕ,
      stepFn e₁ s₁ = m₁ + 1 → stepFn e₁ s₂ = m₂ + 1 → m₁ = m₂ := by
    intro s₁ s₂ m₁ m₂ hs₁ hs₂; dsimp only [stepFn] at hs₁ hs₂
    cases h1 : (wordMachineType2 e₀ (prefixWord (stStream e₁) s₁))[0]? with
    | none => simp [h1] at hs₁
    | some v₁ => cases h2 : (wordMachineType2 e₀ (prefixWord (stStream e₁) s₂))[0]? with
      | none => simp [h2] at hs₂
      | some v₂ =>
        rw [h1] at hs₁; rw [h2] at hs₂
        have hg1 := (isPrefixMonotone_wordMachineType2 e₀).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_left s₁ s₂)) h1
        have hg2 := (isPrefixMonotone_wordMachineType2 e₀).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_right s₁ s₂)) h2
        have hv : v₁ = v₂ := Option.some.inj (hg1.symm.trans hg2)
        dsimp only at hs₁ hs₂; subst hv; omega
  have hp₁_dom : p₁ ∈ choiceNat.dom := by
    rw [mem_choiceNat_dom_iff]; by_contra hall; push Not at hall
    obtain ⟨s₀, hs₀⟩ := (hrange_eq 0).mp (hall 0); obtain ⟨s₁, hs₁⟩ := (hrange_eq 1).mp (hall 1)
    have := hconst_nz s₀ s₁ 0 1 hs₀ hs₁; omega
  obtain ⟨q, hqR, y, hyq, hy⟩ :=
    Problem.isPartialRealizer_iff.mp hR (p := p₁) (x := p₁) (by simp) hp₁_dom
  rw [(by simpa using hyq : y = q), mem_choiceNat_toMultifunction_iff] at hy
  obtain ⟨s, hs⟩ := mem_evalType2_iff_exists_getElem?.mp (he₀ ▸ hqR) 0
  exact hy ((hrange_eq (q 0)).mpr ⟨s, by simp [stepFn, p₁, hs]⟩)

/-- Natural choice absorbs product with the discontinuity problem:
$\mathsf{DIS} \times \mathsf{C}_{\mathbb{N}} \le_{\mathrm{W}} \mathsf{C}_{\mathbb{N}}$. -/
theorem weihrauchReducible_disProblem_prod_choiceNat :
    WeihrauchReducible (disProblem.prod choiceNat) choiceNat := by
  have h1 := strongWeihrauchReducible_prod strongWeihrauchReducible_disProblem_choiceFin_two
    (.refl choiceNat)
  have h2 : StrongWeihrauchReducible ((choiceFin 2).prod choiceNat) choiceNat := by
    let hp (p : ℕ → ℕ) (idx : ℕ) : ℕ :=
      let m := idx.unpair.1; let t := idx.unpair.2
      if p (2 * t) = m % 2 + 1 ∨ p (2 * t + 1) = m / 2 + 1 then m + 1 else 0
    have hbound : Computable fun idx : ℕ ↦ 2 * idx.unpair.2 + 2 :=
      Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
        (Computable.snd.comp Computable.unpair)))
    have hg : Computable₂ fun (w : List ℕ) (idx : ℕ) ↦
        if w.getD (2 * idx.unpair.2) 0 = idx.unpair.1 % 2 + 1 ∨
            w.getD (2 * idx.unpair.2 + 1) 0 = idx.unpair.1 / 2 + 1 then
          idx.unpair.1 + 1 else 0 :=
      have hm := Computable.fst.comp (Computable.unpair.comp Computable.snd)
      have ht := Computable.snd.comp (Computable.unpair.comp Computable.snd)
      ((computable_ite_bool (computable_or.comp
        (computable_eq.comp (computable_list_getD0.comp Computable.fst
            (computable_nat_mul.comp (Computable.const 2) ht))
          (Computable.succ.comp (computable_nat_mod.comp hm (Computable.const 2))))
        (computable_eq.comp (computable_list_getD0.comp Computable.fst
            (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) ht)))
          (Computable.succ.comp (computable_nat_div.comp hm (Computable.const 2)))))
        (Computable.succ.comp hm) (Computable.const 0)).of_eq
          (g := fun p : List ℕ × ℕ ↦
            if p.1.getD (2 * p.2.unpair.2) 0 = p.2.unpair.1 % 2 + 1 ∨
                p.1.getD (2 * p.2.unpair.2 + 1) 0 = p.2.unpair.1 / 2 + 1 then
              p.2.unpair.1 + 1 else 0)
          fun ⟨w, idx⟩ ↦ by simp [Bool.or_eq_true]).to₂
    have hk : Computable₂ fun (w : List ℕ) (i : ℕ) ↦
        let v := w.getD 0 0; if i.bodd then v / 2 else v % 2 :=
      have hv := computable_list_getD0.comp Computable.fst (Computable.const 0)
      (computable_ite_bool (Computable.nat_bodd.comp Computable.snd)
        (computable_nat_div.comp hv (Computable.const 2))
        (computable_nat_mod.comp hv (Computable.const 2))).to₂
    refine strongWeihrauchReducible_iff_pointwise.mpr
      ⟨fun p ↦ Part.some (hp p), fun q ↦ Part.some fun i ↦ if i.bodd then q 0 / 2 else q 0 % 2,
        isType2Computable_bounded hbound hg (fun p idx ↦ by
          dsimp only [hp]; rw [getD_prefixWord p (by omega : 2 * idx.unpair.2 < _),
            getD_prefixWord p (by omega : 2 * idx.unpair.2 + 1 < _)]),
        isType2Computable_bounded (Computable.const 1) hk (fun q i ↦ by
          rw [getD_prefixWord q (by omega : 0 < 1) 0]), fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩
    obtain ⟨hx1, hx2⟩ := Representation.mem_prod_iff.mp hxp
    have hp1 : x.1 = fstStream p := by simpa [← fstStream_eq_evenSubseq] using hx1
    have hp2 : x.2 = sndStream p := by simpa [← sndStream_eq_oddSubseq] using hx2
    obtain ⟨hp1_le, _, hb₀_out⟩ := mem_choiceFin_toMultifunction_iff.mp hy₀.1
    have hq₀_out := mem_choiceNat_toMultifunction_iff.mp hy₀.2
    let m₀ := 2 * y₀.2 0 + y₀.1 0
    have hdom : (choiceNat.toMultifunction (hp p)).Nonempty := by
      refine ⟨fun _ ↦ m₀, mem_choiceNat_toMultifunction_iff.mpr fun ⟨idx, hidx⟩ ↦ ?_⟩
      dsimp only [hp] at hidx; split_ifs at hidx with hor
      · have hm_eq : idx.unpair.1 = m₀ := by omega
        rw [hm_eq, show m₀ % 2 = y₀.1 0 by omega, show m₀ / 2 = y₀.2 0 by omega] at hor
        exact hor.elim
          (fun h ↦ hb₀_out ⟨idx.unpair.2, by simpa [hp1, fstStream_apply] using h⟩)
          (fun h ↦ hq₀_out ⟨idx.unpair.2, by simpa [hp2, sndStream_apply] using h⟩)
    refine ⟨hp p, Part.mem_some _, hp p, by simp, hdom, fun q r hqr hq_rel ↦ ?_⟩
    obtain rfl : r = q := by simpa using hqr
    have hq_out := mem_choiceNat_toMultifunction_iff.mp hq_rel
    let Kq : ℕ → ℕ := fun i ↦ if i.bodd then r 0 / 2 else r 0 % 2
    refine ⟨Kq, Part.mem_some _, (fun _ ↦ r 0 % 2, fun _ ↦ r 0 / 2), ?_, ?_, ?_⟩
    · rw [Problem.prod_ρY, Representation.mem_prod_iff, choiceFin_ρY, choiceNat_ρY,
        ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
        Representation.mem_idBaire_iff, Representation.mem_idBaire_iff]
      exact ⟨by ext i; simp [Kq], by ext i; simp [Kq]⟩
    · refine mem_choiceFin_toMultifunction_iff.mpr ⟨by simpa [hp1] using hp1_le,
        Nat.mod_lt _ (by decide), fun ⟨t, ht⟩ ↦ hq_out ⟨Nat.pair (r 0) t,
          by simp [hp, Or.inl (by simpa [hp1, fstStream_apply] using ht)]⟩⟩
    · refine mem_choiceNat_toMultifunction_iff.mpr fun ⟨t, ht⟩ ↦ hq_out ⟨Nat.pair (r 0) t,
        by simp [hp, Or.inr (by simpa [hp2, sndStream_apply] using ht)]⟩
  exact (h1.trans h2).weihrauchReducible

end ChoiceNat

end Papers.arxiv_2402_13163
