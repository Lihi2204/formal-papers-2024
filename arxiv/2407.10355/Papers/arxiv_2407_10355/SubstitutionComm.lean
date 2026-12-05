module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.Defs
public import Papers.arxiv_2407_10355.Substitution
public import Papers.arxiv_2407_10355.SRE
public import Papers.arxiv_2407_10355.SubstitutionBounds
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 3.1: Commutation of Quotients and Alphabet Substitution

Formalization of Subsection 3.1 (`main.tex:1001-1113`) of Jérôme Guyot, *On state complexity for
subword-closed languages* (`arXiv:2407.10355`).

## Main definitions

- `alphabetPlusEps`: `Σ(L) ∪ {ε} = ↓(Σ(L))` (`main.tex:1008, 1042`)
- `alphabetCharLang`: `Σ(L)` as a language of single-letter words (`main.tex:1095`)
- `HasNoStarContaining`: predicate that a product `I` has no star-atom `B^*` with `a ∈ B`

## Main results

- `quotientSet_singleSubst_comm`: Proposition `prop_commmmmute` (`main.tex:1040-1075`) in full
  generality, including star-atoms `B^*` with `a ∉ B`
- `quotientSet_letterCons_eq`: sharp Lemma `lemme_R_rho` (`main.tex:1006-1038`) for letter-atoms
- `lemme_R_rho_counterexample`: Case-1 counterexample to Lemma `lemme_R_rho` for star-atoms
- `example_not_pointwise_comm`: Remark (`main.tex:1078-1083`) showing pointwise commutation fails
- `quotientComplexity_singleSubst_downClosure_alphabet_le`: Proposition (`main.tex:1093-1112`),
  `κ(↓(w)^{a ← Σ(w)}) ≤ κ(↓(w))`
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α : Type*}

/-! ### Subsection 3.1: Singular substitution when `K = ↓(Σ(L))` (`main.tex:1001-1112`) -/

/-- Helper language `K_S = {ε} ∪ {[c] | c ∈ S}` for a set `S : Set α`. -/
private def setPlusEps (S : Set α) : Language α :=
  { w | w = [] ∨ ∃ c ∈ S, w = [c] }

/-- `Σ(L) ∪ {ε} = ↓(Σ(L))` (`main.tex:1008, 1042`). -/
def alphabetPlusEps (L : Language α) : Language α :=
  setPlusEps (langAlphabet L)

/-- Membership in `alphabetPlusEps L`. -/
@[simp]
theorem mem_alphabetPlusEps {L : Language α} {w : List α} :
    w ∈ alphabetPlusEps L ↔ w = [] ∨ ∃ c ∈ langAlphabet L, w = [c] := by
  unfold alphabetPlusEps setPlusEps; rfl

/-- `Σ(L)` as a language of single-letter words (`main.tex:1095`). -/
def alphabetCharLang (L : Language α) : Language α :=
  { w | ∃ c ∈ langAlphabet L, w = [c] }

/-- Membership in `alphabetCharLang L`. -/
@[simp]
theorem mem_alphabetCharLang {L : Language α} {w : List α} :
    w ∈ alphabetCharLang L ↔ ∃ c ∈ langAlphabet L, w = [c] := by
  unfold alphabetCharLang; rfl

/-- `alphabetPlusEps L = alphabetCharLang L + 1`. -/
theorem alphabetPlusEps_eq_add_one (L : Language α) :
    alphabetPlusEps L = alphabetCharLang L + 1 := by
  ext w
  rw [mem_alphabetPlusEps, Language.mem_add, Language.mem_one]
  exact or_comm

/-- Predicate that a product of atoms `I` contains no star-atom `B^*` with `a ∈ B`
(`main.tex:1008, 1042`). -/
def HasNoStarContaining (a : α) (I : AtomProduct α) : Prop :=
  ∀ B : Set α, Atom.star B ∈ I → a ∉ B

/-- Characterization of `HasNoStarContaining`. -/
theorem hasNoStarContaining_iff {a : α} {I : AtomProduct α} :
    HasNoStarContaining a I ↔ ∀ B : Set α, Atom.star B ∈ I → a ∉ B := by
  unfold HasNoStarContaining; rfl

/-- `K_S = {ε} ∪ {[c] | c ∈ S}` for a set `S : Set α` is downward closed. -/
private theorem isDownwardClosed_setPlusEps (S : Set α) :
    IsDownwardClosed (setPlusEps S) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rcases hy with rfl | ⟨c, hc, rfl⟩
  · exact Or.inl (List.sublist_nil.mp hxy)
  · cases hxy with
    | cons _ h => exact Or.inl (List.sublist_nil.mp h)
    | cons_cons _ h => rw [List.sublist_nil.mp h]; exact Or.inr ⟨c, hc, rfl⟩

/-- Single-letter quotient of `K_S` by `b ∈ S` is `1`. -/
private theorem leftQuotient_setPlusEps_char_of_mem {S : Set α} {b : α} (hb : b ∈ S) :
    (setPlusEps S).leftQuotient [b] = 1 := by
  ext y
  rw [Language.mem_leftQuotient, Language.mem_one]
  constructor
  · rintro (hnil | ⟨c, _, hc⟩)
    · exact absurd hnil (List.cons_ne_nil _ _)
    · exact (List.cons.inj hc).2
  · rintro rfl; exact Or.inr ⟨b, hb, rfl⟩

/-- Single-letter quotient of `K_S` by `b ∉ S` is `0`. -/
private theorem leftQuotient_setPlusEps_char_of_notMem {S : Set α} {b : α} (hb : b ∉ S) :
    (setPlusEps S).leftQuotient [b] = 0 := by
  ext y
  simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
  rintro (hnil | ⟨c, hcS, hc⟩)
  · exact List.cons_ne_nil _ _ hnil
  · rcases List.cons.inj hc with ⟨rfl, -⟩
    exact hb hcS

/-- Evaluating a list of letter-atoms gives the downward closure of the underlying word. -/
private theorem atomProduct_eval_map_letter (w : List α) :
    AtomProduct.eval (w.map Atom.letter) = downClosure ({w} : Language α) := by
  induction w with
  | nil => ext y; simp [Language.mem_one]
  | cons c ws ih =>
    simp only [List.map_cons, AtomProduct.eval_cons, Atom.eval_letter, ih]
    ext y
    rw [Language.mem_mul, mem_downClosure_singleton]
    constructor
    · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [Language.mem_add, Language.mem_one] at hx₁
      rw [mem_downClosure_singleton] at hx₂
      rcases hx₁ with hc | rfl
      · have hc' : x₁ = [c] := hc; subst hc'; exact hx₂.cons_cons c
      · exact hx₂.cons c
    · intro hy
      cases hy with
      | cons _ h => exact ⟨[], Or.inr rfl, y, mem_downClosure_singleton.mpr h, rfl⟩
      | cons_cons _ h => exact ⟨[c], Or.inl rfl, _, mem_downClosure_singleton.mpr h, rfl⟩

/-- Every word in `singleSubst a K_S I.eval` has at most `I.length` occurrences of `a` when
`HasNoStarContaining a I`. -/
private theorem count_le_length_of_hasNoStarContaining [DecidableEq α] {a : α} {S : Set α}
    {I : AtomProduct α} (hno : HasNoStarContaining a I) {z : List α}
    (hz : z ∈ singleSubst a (setPlusEps S) (AtomProduct.eval I)) :
    z.count a ≤ I.length := by
  let KS : Language α := setPlusEps S
  induction I generalizing z with
  | nil =>
    rw [AtomProduct.eval_nil, singleSubst_one, Language.mem_one] at hz
    simp [hz]
  | cons e J ih =>
    rw [AtomProduct.eval_cons, singleSubst_mul, Language.mem_mul] at hz
    rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hnoJ : HasNoStarContaining a J := fun B hB ↦ hno B (List.mem_cons_of_mem e hB)
    have h2 : z₂.count a ≤ J.length := ih hnoJ hz₂
    have h1 : z₁.count a ≤ 1 := by
      rcases mem_singleSubst.mp hz₁ with ⟨w, hw, hzw⟩
      cases e with
      | letter c =>
        rw [Atom.eval_letter, Language.mem_add, Language.mem_one] at hw
        rcases hw with hc | rfl
        · have hc' : w = [c] := hc; subst hc'
          rw [substWord_singleton] at hzw
          by_cases hca : c = a
          · simp only [hca, ↓reduceIte] at hzw
            rcases hzw with rfl | ⟨d, -, rfl⟩
            · simp
            · by_cases hda : d = a <;> simp [hda]
          · simp only [hca, ↓reduceIte] at hzw
            have hzw' : z₁ = [c] := hzw; subst hzw'
            rw [List.count_eq_zero.mpr (by simp [Ne.symm hca])]; omega
        · rw [substWord_nil, Language.mem_one] at hzw; simp [hzw]
      | star B =>
        have haB : a ∉ B := hno B List.mem_cons_self
        have haw : a ∉ w := fun h ↦ haB (Atom.mem_eval_star.mp hw a h)
        have hzw' : z₁ = w := by
          have : singleSubst a KS ({w} : Language α) = {w} :=
            singleSubst_eq_self_of_not_mem_langAlphabet
              (fun h ↦ by rcases mem_langAlphabet.mp h with ⟨u, hu, hau⟩
                          have hu' : u = w := hu; exact haw (hu' ▸ hau)) KS
          have hmem : z₁ ∈ ({w} : Language α) := by
            rw [← this]; exact mem_singleSubst.mpr ⟨w, rfl, hzw⟩
          exact hmem
        subst hzw'
        rw [List.count_eq_zero.mpr haw]; omega
    rw [List.count_append, List.length_cons]
    omega

/-- Generalized Proposition `prop_commmmmute` (`main.tex:1040-1075`): for ANY product `I` with
`HasNoStarContaining a I` and ANY set `S ⊇ langAlphabet I.eval`, letting `K_S = {ε} ∪ {[c]|c ∈ S}`,
we have `quotientSet (I^{a ← K_S}) = (·)^{a ← K_S} '' quotientSet I`. -/
private theorem quotientSet_singleSubst_comm_set [DecidableEq α] (a : α) (S : Set α) :
    ∀ (n : ℕ) (I : AtomProduct α), I.length ≤ n →
      HasNoStarContaining a I → langAlphabet (AtomProduct.eval I) ⊆ S →
      quotientSet (singleSubst a (setPlusEps S) (AtomProduct.eval I)) =
        (singleSubst a (setPlusEps S)) '' quotientSet (AtomProduct.eval I) := by
  intro n
  have hKS_dc : IsDownwardClosed (setPlusEps S) := isDownwardClosed_setPlusEps S
  induction n with
  | zero =>
    intro I hlen _ _
    have hnil : I = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    rw [AtomProduct.eval_nil, singleSubst_one]
    ext R
    simp only [Set.mem_image]
    constructor
    · intro hR
      refine ⟨R, hR, ?_⟩
      rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
      cases x with
      | nil => simp
      | cons c xs =>
        have h0 : (1 : Language α).leftQuotient (c :: xs) = 0 := by
          ext y; simp [Language.mem_leftQuotient, Language.mem_one]
        rw [h0, singleSubst_zero]
    · rintro ⟨Q, hQ, rfl⟩
      rcases mem_quotientSet.mp hQ with ⟨x, rfl⟩
      cases x with
      | nil => simp only [Language.leftQuotient_nil, singleSubst_one]; exact self_mem_quotientSet 1
      | cons c xs =>
        have h0 : (1 : Language α).leftQuotient (c :: xs) = 0 := by
          ext y; simp [Language.mem_leftQuotient, Language.mem_one]
        rw [h0, singleSubst_zero]
        exact mem_quotientSet.mpr ⟨c :: xs, h0⟩
  | succ m ih =>
    intro I hlen hno hIS
    apply Set.Subset.antisymm
    · -- `⊆`: by reverse induction on the word `x`.
      rintro _ hR
      rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
      clear hR
      induction x using List.reverseRecOn with
      | nil => exact ⟨AtomProduct.eval I, self_mem_quotientSet _, by simp⟩
      | append_singleton x' b ihx =>
        have hstep : (singleSubst a (setPlusEps S) (AtomProduct.eval I)).leftQuotient (x' ++ [b]) =
            ((singleSubst a (setPlusEps S) (AtomProduct.eval I)).leftQuotient x').leftQuotient
              [b] := by
          ext y; simp [Language.mem_leftQuotient, List.append_assoc]
        rw [hstep]
        rcases ihx with ⟨Q, hQ, hEq⟩
        rw [← hEq]
        have hQ_dc : IsDownwardClosed Q := by
          rcases mem_quotientSet.mp hQ with ⟨z, rfl⟩
          exact isDownwardClosed_leftQuotient (AtomProduct.isDownwardClosed_eval I) z
        have hQa : Q.leftQuotient [a] ∈ quotientSet (AtomProduct.eval I) := by
          rcases mem_quotientSet.mp hQ with ⟨z, rfl⟩
          exact mem_quotientSet.mpr
            ⟨z ++ [a], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        have hQb : Q.leftQuotient [b] ∈ quotientSet (AtomProduct.eval I) := by
          rcases mem_quotientSet.mp hQ with ⟨z, rfl⟩
          exact mem_quotientSet.mpr
            ⟨z ++ [b], by ext y; simp [Language.mem_leftQuotient, List.append_assoc]⟩
        rw [leftQuotient_singleSubst_char hQ_dc a b]
        split_ifs with hba
        · subst hba
          by_cases hbS : b ∈ S
          · rw [leftQuotient_setPlusEps_char_of_mem hbS]
            exact ⟨Q.leftQuotient [b], hQa, by simp⟩
          · rw [leftQuotient_setPlusEps_char_of_notMem hbS]
            have hbQ : b ∉ langAlphabet Q := fun h ↦ hbS (hIS (by
              rcases mem_langAlphabet.mp h with ⟨w, hw, hbw⟩
              exact mem_langAlphabet.mpr
                ⟨w, le_of_mem_quotientSet_of_isDownwardClosed
                  (AtomProduct.isDownwardClosed_eval I) hQ hw, hbw⟩))
            have hQ0 : Q.leftQuotient [b] = 0 :=
              leftQuotient_char_eq_zero_of_not_mem_langAlphabet hbQ
            exact ⟨Q.leftQuotient [b], hQa, by rw [hQ0, singleSubst_zero, zero_mul]⟩
        · by_cases hbS : b ∈ S
          · rw [leftQuotient_setPlusEps_char_of_mem hbS, one_mul]
            rcases two_quotients_for_ideals I hQb hQa with hle | hle
            · refine ⟨Q.leftQuotient [a], hQa, ?_⟩
              apply le_antisymm
              · intro y hy; exact Or.inr hy
              · intro y hy; rcases hy with hy | hy
                · exact singleSubst_mono le_rfl hle hy
                · exact hy
            · refine ⟨Q.leftQuotient [b], hQb, ?_⟩
              apply le_antisymm
              · intro y hy; exact Or.inl hy
              · intro y hy; rcases hy with hy | hy
                · exact hy
                · exact singleSubst_mono le_rfl hle hy
          · rw [leftQuotient_setPlusEps_char_of_notMem hbS]
            exact ⟨Q.leftQuotient [b], hQb, by simp⟩
    · -- `⊇`: for `Q ∈ quotientSet I.eval`, show `singleSubst a (setPlusEps S) Q` is a quotient.
      rintro _ ⟨Q, hQ, rfl⟩
      by_cases hQI : Q = AtomProduct.eval I
      · subst hQI; exact self_mem_quotientSet _
      · by_cases hQ0 : Q = 0
        · subst hQ0
          rw [singleSubst_zero]
          refine (zero_mem_quotientSet_iff_of_isDownwardClosed
            (isDownwardClosed_singleSubst (AtomProduct.isDownwardClosed_eval I) hKS_dc a)).mpr ?_
          intro htop
          have hmem : List.replicate (I.length + 1) a ∈
              singleSubst a (setPlusEps S) (AtomProduct.eval I) := htop ▸ trivial
          have hle := count_le_length_of_hasNoStarContaining hno hmem
          simp at hle
        · cases I with
          | nil =>
            rcases mem_quotientSet.mp hQ with ⟨x, hx⟩
            cases x with
            | nil => exact absurd (by simpa using hx.symm) hQI
            | cons c xs =>
              exfalso; apply hQ0; rw [← hx]
              ext y; simp [Language.mem_leftQuotient, Language.mem_one]
          | cons e J =>
            have hJlen : J.length ≤ m := by simp at hlen; omega
            have hnoJ : HasNoStarContaining a J := fun B hB ↦ hno B (List.mem_cons_of_mem e hB)
            have hJS : langAlphabet (AtomProduct.eval J) ⊆ S := fun c hc ↦
              hIS (by rcases mem_langAlphabet.mp hc with ⟨w, hw, hcw⟩
                      exact mem_langAlphabet.mpr
                        ⟨w, AtomProduct.eval_le_of_isSuffix (List.suffix_cons e J) hw, hcw⟩)
            have hihJ := ih J hJlen hnoJ hJS
            cases e with
            | letter c =>
              have hcS : c ∈ S := hIS (mem_langAlphabet.mpr ⟨[c], by
                rw [AtomProduct.eval_cons, Atom.eval_letter]
                exact ⟨[c], Or.inl rfl, [], AtomProduct.nil_mem_eval J, rfl⟩,
                List.mem_cons_self⟩)
              have hstep_c :
                  (singleSubst a (setPlusEps S) (AtomProduct.eval (.letter c :: J))).leftQuotient
                    [c] = singleSubst a (setPlusEps S) (AtomProduct.eval J) := by
                rw [AtomProduct.eval_cons, singleSubst_mul]
                have hρc : singleSubst a (setPlusEps S) (Atom.eval (.letter c)) =
                    if c = a then setPlusEps S else Atom.eval (.letter c) := by
                  rw [Atom.eval_letter, singleSubst_add, singleSubst_singleton, singleSubst_one,
                    substWord_singleton]
                  split_ifs with hca
                  · apply le_antisymm
                    · intro y hy; rcases hy with hy | hy
                      · exact hy
                      · exact Or.inl hy
                    · intro y hy; exact Or.inl hy
                  · rfl
                rw [hρc]
                have hdc1 : IsDownwardClosed
                    (if c = a then setPlusEps S else Atom.eval (.letter c)) := by
                  split_ifs
                  · exact hKS_dc
                  · exact Atom.isDownwardClosed_eval (.letter c)
                have hne1 : ∃ w, w ∈
                    (if c = a then setPlusEps S else Atom.eval (.letter c)) := by
                  split_ifs
                  · exact ⟨[], Or.inl rfl⟩
                  · exact ⟨[], Atom.nil_mem_eval (.letter c)⟩
                rw [leftQuotient_mul_char_of_isDownwardClosed hdc1 hne1]
                have hq1 : (if c = a then setPlusEps S else
                    Atom.eval (.letter c)).leftQuotient [c] = 1 := by
                  split_ifs with hca
                  · exact leftQuotient_setPlusEps_char_of_mem hcS
                  · exact leftQuotient_atom_letter_eq_one c
                rw [hq1, one_mul]
                apply le_antisymm
                · intro y hy; rcases hy with hy | hy
                  · exact hy
                  · exact le_of_mem_quotientSet_of_isDownwardClosed
                      (isDownwardClosed_singleSubst (AtomProduct.isDownwardClosed_eval J) hKS_dc a)
                      (mem_quotientSet.mpr ⟨[c], rfl⟩) hy
                · intro y hy; exact Or.inl hy
              -- And `Q ∈ quotientSet J.eval` because `Q ≠ (letter c :: J).eval`!
              have hQJ : Q ∈ quotientSet (AtomProduct.eval J) := by
                rcases mem_quotientSet.mp hQ with ⟨x, hx⟩
                cases x with
                | nil => exact absurd (by simpa using hx.symm) hQI
                | cons d xs =>
                  have hx' : Q =
                      ((AtomProduct.eval (.letter c :: J)).leftQuotient [d]).leftQuotient xs := by
                    rw [← hx]; ext y; simp [Language.mem_leftQuotient]
                  rw [hx']
                  have hd : (AtomProduct.eval (.letter c :: J)).leftQuotient [d] =
                      if c = d then AtomProduct.eval J
                      else (AtomProduct.eval J).leftQuotient [d] := by
                    rw [AtomProduct.eval_cons,
                      leftQuotient_mul_char_of_isDownwardClosed
                        (Atom.isDownwardClosed_eval (.letter c))
                        ⟨[], Atom.nil_mem_eval _⟩]
                    split_ifs with hcd
                    · subst hcd
                      rw [leftQuotient_atom_letter_eq_one, one_mul]
                      apply le_antisymm
                      · intro y hy; rcases hy with hy | hy
                        · exact hy
                        · have hy' : y ∈ (AtomProduct.eval J).leftQuotient [c] := hy
                          rw [Language.mem_leftQuotient] at hy'
                          exact isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval J)
                            (List.sublist_cons_self c y) hy'
                      · intro y hy; exact Or.inl hy
                    · rw [leftQuotient_atom_letter_eq_zero hcd, zero_mul, zero_add]
                  rw [hd]
                  split_ifs with hcd
                  · exact mem_quotientSet.mpr ⟨xs, rfl⟩
                  · exact mem_quotientSet.mpr ⟨d :: xs, by ext y; simp [Language.mem_leftQuotient]⟩
              have hmemJ : singleSubst a (setPlusEps S) Q ∈
                  quotientSet (singleSubst a (setPlusEps S) (AtomProduct.eval J)) := by
                rw [hihJ]; exact ⟨Q, hQJ, rfl⟩
              rcases mem_quotientSet.mp hmemJ with ⟨y, hy⟩
              exact mem_quotientSet.mpr ⟨c :: y, by
                rw [← hy, ← hstep_c]; ext w; simp [Language.mem_leftQuotient]⟩
            | star B =>
              have haB : a ∉ B := hno B List.mem_cons_self
              have hρB : singleSubst a (setPlusEps S) (Atom.eval (.star B)) =
                  Atom.eval (.star B) :=
                singleSubst_eq_self_of_not_mem_langAlphabet (fun h ↦ by
                  rcases mem_langAlphabet.mp h with ⟨w, hw, haw⟩
                  exact haB (Atom.mem_eval_star.mp hw a haw)) (setPlusEps S)
              -- Step 0: any word over `B` leaves `B^* J` invariant under left quotient.
              have hq_allB : ∀ w : List α, (∀ c ∈ w, c ∈ B) →
                  (AtomProduct.eval (.star B :: J)).leftQuotient w =
                    AtomProduct.eval (.star B :: J) := by
                intro w hwB
                induction w using List.reverseRecOn with
                | nil => simp
                | append_singleton p c ihp =>
                  have hstep : (AtomProduct.eval (.star B :: J)).leftQuotient (p ++ [c]) =
                      ((AtomProduct.eval (.star B :: J)).leftQuotient p).leftQuotient [c] := by
                    ext y; simp [Language.mem_leftQuotient, List.append_assoc]
                  rw [hstep, ihp (fun e he ↦ hwB e (List.mem_append_left [c] he))]
                  have hcB : c ∈ B := hwB c (List.mem_append_right p List.mem_cons_self)
                  rw [AtomProduct.eval_cons,
                    leftQuotient_mul_char_of_isDownwardClosed
                      (Atom.isDownwardClosed_eval (.star B))
                      ⟨[], Atom.nil_mem_eval _⟩, leftQuotient_atom_star_eq_self hcB]
                  apply le_antisymm
                  · intro y hy; rcases hy with hy | hy
                    · exact hy
                    · have hy' : y ∈ (AtomProduct.eval J).leftQuotient [c] := hy
                      rw [Language.mem_leftQuotient] at hy'
                      exact ⟨[], Atom.nil_mem_eval (.star B), y,
                        isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval J)
                          (List.sublist_cons_self c y) hy', rfl⟩
                  · intro y hy; exact Or.inl hy
              -- Split `x` at its first letter `d ∉ B` (must exist since `Q ≠ I.eval`).
              rcases mem_quotientSet.mp hQ with ⟨x, hx⟩
              have hex_notB : ∃ x₁ d x₂, x = x₁ ++ d :: x₂ ∧ (∀ c ∈ x₁, c ∈ B) ∧ d ∉ B := by
                have hex : ∃ c ∈ x, c ∉ B := by
                  by_contra hall
                  push Not at hall
                  exact hQI (hx.symm.trans (hq_allB x hall))
                clear hx hQ0 hQI hQ hq_allB
                induction x with
                | nil => rcases hex with ⟨c, hc, -⟩; cases hc
                | cons c xs ihx =>
                  by_cases hcB : c ∈ B
                  · have hex' : ∃ d ∈ xs, d ∉ B := by
                      rcases hex with ⟨d, hd, hdB⟩
                      rcases List.mem_cons.mp hd with rfl | hd'
                      · exact absurd hcB hdB
                      · exact ⟨d, hd', hdB⟩
                    rcases ihx hex' with ⟨x₁, d, x₂, rfl, h1, hdB⟩
                    refine ⟨c :: x₁, d, x₂, rfl, fun e he ↦ ?_, hdB⟩
                    rcases List.mem_cons.mp he with rfl | he'
                    · exact hcB
                    · exact h1 e he'
                  · exact ⟨[], c, xs, rfl, (fun _ h ↦ nomatch h), hcB⟩
              rcases hex_notB with ⟨x₁, d, x₂, rfl, hx₁B, hdB⟩
              -- Step 1: `I.eval / x₁ = I.eval` and `I.eval / [d] = J.eval / [d]`.
              have hq_x₁ : (AtomProduct.eval (.star B :: J)).leftQuotient x₁ =
                  AtomProduct.eval (.star B :: J) := hq_allB x₁ hx₁B
              have hq_d : ∀ (M : Language α), ∀ e ∉ B,
                  (Atom.eval (.star B) * M).leftQuotient [e] = M.leftQuotient [e] := by
                intro M e heB
                rw [leftQuotient_mul_char_of_isDownwardClosed (Atom.isDownwardClosed_eval (.star B))
                  ⟨[], Atom.nil_mem_eval _⟩, leftQuotient_atom_star_eq_zero heB, zero_mul,
                  zero_add]
              have hQ_eq : Q = ((AtomProduct.eval J).leftQuotient [d]).leftQuotient x₂ := by
                rw [← hx]
                have h1 : (AtomProduct.eval (.star B :: J)).leftQuotient (x₁ ++ d :: x₂) =
                    (((AtomProduct.eval (.star B :: J)).leftQuotient x₁).leftQuotient
                      [d]).leftQuotient x₂ := by
                  ext y; simp [Language.mem_leftQuotient, List.append_assoc]
                rw [h1, hq_x₁, AtomProduct.eval_cons, hq_d _ d hdB]
              -- Step 2: `Q ∈ quotientSet J.eval` and since `Q ≠ 0`, `d ∈ langAlphabet J.eval ⊆ S`.
              have hJd_ne : (AtomProduct.eval J).leftQuotient [d] ≠ 0 := by
                intro h0; apply hQ0; rw [hQ_eq, h0]; ext y; simp [Language.mem_leftQuotient]
              have hdS : d ∈ S := by
                have hne : ∃ y, y ∈ (AtomProduct.eval J).leftQuotient [d] := by
                  by_contra hE; push Not at hE; apply hJd_ne; ext y; simp [hE y]
                rcases hne with ⟨y, hy⟩
                rw [Language.mem_leftQuotient] at hy
                exact hJS (mem_langAlphabet.mpr ⟨d :: y, hy, List.mem_cons_self⟩)
              -- Also `ρ (.star B :: J) = B^* * ρ J`, so for `e ∉ B`, `(ρ I) / [e] = (ρ J) / [e]`.
              have hρI_eq : singleSubst a (setPlusEps S) (AtomProduct.eval (.star B :: J)) =
                  Atom.eval (.star B) * singleSubst a (setPlusEps S) (AtomProduct.eval J) := by
                rw [AtomProduct.eval_cons, singleSubst_mul, hρB]
              by_cases hda : d = a
              · subst hda
                have hρ_a : (singleSubst d (setPlusEps S)
                      (AtomProduct.eval (.star B :: J))).leftQuotient [d] =
                    singleSubst d (setPlusEps S) ((AtomProduct.eval J).leftQuotient [d]) := by
                  rw [hρI_eq, hq_d _ d hdB,
                    leftQuotient_singleSubst_char (AtomProduct.isDownwardClosed_eval J) d d]
                  simp only [↓reduceIte, leftQuotient_setPlusEps_char_of_mem hdS, one_mul]
                rcases leftQuotient_atomProduct_char_eq_suffix J d with h0 | ⟨J', hJ'J, hJ'eq⟩
                · exact absurd h0 hJd_ne
                · have hJ'len : J'.length ≤ m := hJ'J.length_le.trans hJlen
                  have hnoJ' : HasNoStarContaining d J' :=
                    fun C hC ↦ hnoJ C (hJ'J.subset hC)
                  have hJ'S : langAlphabet (AtomProduct.eval J') ⊆ S := fun c hc ↦
                    hJS (by rcases mem_langAlphabet.mp hc with ⟨w, hw, hcw⟩
                            exact mem_langAlphabet.mpr
                              ⟨w, AtomProduct.eval_le_of_isSuffix hJ'J hw, hcw⟩)
                  have hQJ' : Q ∈ quotientSet (AtomProduct.eval J') := by
                    rw [hQ_eq, hJ'eq]; exact mem_quotientSet.mpr ⟨x₂, rfl⟩
                  have hmemJ' : singleSubst d (setPlusEps S) Q ∈
                      quotientSet (singleSubst d (setPlusEps S) (AtomProduct.eval J')) := by
                    rw [ih J' hJ'len hnoJ' hJ'S]; exact ⟨Q, hQJ', rfl⟩
                  rcases mem_quotientSet.mp hmemJ' with ⟨y, hy⟩
                  exact mem_quotientSet.mpr ⟨d :: y, by
                    rw [← hy, ← hJ'eq, ← hρ_a]; ext w; simp [Language.mem_leftQuotient]⟩
              · rcases two_quotients_for_ideals J (mem_quotientSet.mpr ⟨[d], rfl⟩)
                    (mem_quotientSet.mpr ⟨[a], rfl⟩) with hle | hle
                · by_cases heq : (AtomProduct.eval J).leftQuotient [d] =
                      (AtomProduct.eval J).leftQuotient [a]
                  · have hρ_d : (singleSubst a (setPlusEps S)
                          (AtomProduct.eval (.star B :: J))).leftQuotient [d] =
                        singleSubst a (setPlusEps S) ((AtomProduct.eval J).leftQuotient [d]) := by
                      rw [hρI_eq, hq_d _ d hdB,
                        leftQuotient_singleSubst_char (AtomProduct.isDownwardClosed_eval J) a d]
                      simp only [hda, ↓reduceIte, leftQuotient_setPlusEps_char_of_mem hdS,
                        one_mul, heq]
                      exact add_idem _
                    rcases leftQuotient_atomProduct_char_eq_suffix J d with h0 | ⟨J', hJ'J, hJ'eq⟩
                    · exact absurd h0 hJd_ne
                    · have hJ'len : J'.length ≤ m := hJ'J.length_le.trans hJlen
                      have hnoJ' : HasNoStarContaining a J' :=
                        fun C hC ↦ hnoJ C (hJ'J.subset hC)
                      have hJ'S : langAlphabet (AtomProduct.eval J') ⊆ S := fun c hc ↦
                        hJS (by rcases mem_langAlphabet.mp hc with ⟨w, hw, hcw⟩
                                exact mem_langAlphabet.mpr
                                  ⟨w, AtomProduct.eval_le_of_isSuffix hJ'J hw, hcw⟩)
                      have hQJ' : Q ∈ quotientSet (AtomProduct.eval J') := by
                        rw [hQ_eq, hJ'eq]; exact mem_quotientSet.mpr ⟨x₂, rfl⟩
                      have hmemJ' : singleSubst a (setPlusEps S) Q ∈
                          quotientSet (singleSubst a (setPlusEps S) (AtomProduct.eval J')) := by
                        rw [ih J' hJ'len hnoJ' hJ'S]; exact ⟨Q, hQJ', rfl⟩
                      rcases mem_quotientSet.mp hmemJ' with ⟨y, hy⟩
                      exact mem_quotientSet.mpr ⟨d :: y, by
                        rw [← hy, ← hJ'eq, ← hρ_d]; ext w; simp [Language.mem_leftQuotient]⟩
                  · -- Strict `J / [d] < J / [a]`: use `a ∉ B`, `(J / [a]) / [d] = J / [d]`!
                    have hlt : (AtomProduct.eval J).leftQuotient [d] <
                        (AtomProduct.eval J).leftQuotient [a] := lt_of_le_of_ne hle heq
                    have hJa_ne : (AtomProduct.eval J).leftQuotient [a] ≠ 0 := by
                      intro h0; rw [h0] at hlt; exact not_lt_of_ge bot_le hlt
                    have haS : a ∈ S := by
                      have hne : ∃ y, y ∈ (AtomProduct.eval J).leftQuotient [a] := by
                        by_contra hE; push Not at hE; apply hJa_ne; ext y; simp [hE y]
                      rcases hne with ⟨y, hy⟩
                      rw [Language.mem_leftQuotient] at hy
                      exact hJS (mem_langAlphabet.mpr ⟨a :: y, hy, List.mem_cons_self⟩)
                    have hρ_a : (singleSubst a (setPlusEps S)
                          (AtomProduct.eval (.star B :: J))).leftQuotient [a] =
                        singleSubst a (setPlusEps S) ((AtomProduct.eval J).leftQuotient [a]) := by
                      rw [hρI_eq, hq_d _ a haB,
                        leftQuotient_singleSubst_char (AtomProduct.isDownwardClosed_eval J) a a]
                      simp only [↓reduceIte, leftQuotient_setPlusEps_char_of_mem haS, one_mul]
                    have hqd : ((AtomProduct.eval J).leftQuotient [a]).leftQuotient [d] =
                        (AtomProduct.eval J).leftQuotient [d] :=
                      leftQuotient_atomProduct_char_of_lt J hlt
                    rcases leftQuotient_atomProduct_char_eq_suffix J a with h0 | ⟨J', hJ'J, hJ'eq⟩
                    · exact absurd h0 hJa_ne
                    · have hJ'len : J'.length ≤ m := hJ'J.length_le.trans hJlen
                      have hnoJ' : HasNoStarContaining a J' :=
                        fun C hC ↦ hnoJ C (hJ'J.subset hC)
                      have hJ'S : langAlphabet (AtomProduct.eval J') ⊆ S := fun c hc ↦
                        hJS (by rcases mem_langAlphabet.mp hc with ⟨w, hw, hcw⟩
                                exact mem_langAlphabet.mpr
                                  ⟨w, AtomProduct.eval_le_of_isSuffix hJ'J hw, hcw⟩)
                      have hQJ' : Q ∈ quotientSet (AtomProduct.eval J') := by
                        rw [hQ_eq, ← hqd, hJ'eq]
                        exact mem_quotientSet.mpr
                          ⟨d :: x₂, by ext y; simp [Language.mem_leftQuotient]⟩
                      have hmemJ' : singleSubst a (setPlusEps S) Q ∈
                          quotientSet (singleSubst a (setPlusEps S) (AtomProduct.eval J')) := by
                        rw [ih J' hJ'len hnoJ' hJ'S]; exact ⟨Q, hQJ', rfl⟩
                      rcases mem_quotientSet.mp hmemJ' with ⟨y, hy⟩
                      exact mem_quotientSet.mpr ⟨a :: y, by
                        rw [← hy, ← hJ'eq, ← hρ_a]; ext w; simp [Language.mem_leftQuotient]⟩
                · -- `J / [a] ≤ J / [d]`: `(ρ I) / [d] = ρ (J / [d])`!
                  have hρ_d : (singleSubst a (setPlusEps S)
                        (AtomProduct.eval (.star B :: J))).leftQuotient [d] =
                      singleSubst a (setPlusEps S) ((AtomProduct.eval J).leftQuotient [d]) := by
                    rw [hρI_eq, hq_d _ d hdB,
                      leftQuotient_singleSubst_char (AtomProduct.isDownwardClosed_eval J) a d]
                    simp only [hda, ↓reduceIte, leftQuotient_setPlusEps_char_of_mem hdS, one_mul]
                    apply le_antisymm
                    · intro y hy; rcases hy with hy | hy
                      · exact hy
                      · exact singleSubst_mono le_rfl hle hy
                    · intro y hy; exact Or.inl hy
                  rcases leftQuotient_atomProduct_char_eq_suffix J d with h0 | ⟨J', hJ'J, hJ'eq⟩
                  · exact absurd h0 hJd_ne
                  · have hJ'len : J'.length ≤ m := hJ'J.length_le.trans hJlen
                    have hnoJ' : HasNoStarContaining a J' :=
                      fun C hC ↦ hnoJ C (hJ'J.subset hC)
                    have hJ'S : langAlphabet (AtomProduct.eval J') ⊆ S := fun c hc ↦
                      hJS (by rcases mem_langAlphabet.mp hc with ⟨w, hw, hcw⟩
                              exact mem_langAlphabet.mpr
                                ⟨w, AtomProduct.eval_le_of_isSuffix hJ'J hw, hcw⟩)
                    have hQJ' : Q ∈ quotientSet (AtomProduct.eval J') := by
                      rw [hQ_eq, hJ'eq]; exact mem_quotientSet.mpr ⟨x₂, rfl⟩
                    have hmemJ' : singleSubst a (setPlusEps S) Q ∈
                        quotientSet (singleSubst a (setPlusEps S) (AtomProduct.eval J')) := by
                      rw [ih J' hJ'len hnoJ' hJ'S]; exact ⟨Q, hQJ', rfl⟩
                    rcases mem_quotientSet.mp hmemJ' with ⟨y, hy⟩
                    exact mem_quotientSet.mpr ⟨d :: y, by
                      rw [← hy, ← hJ'eq, ← hρ_d]; ext w; simp [Language.mem_leftQuotient]⟩

/-- Proposition `prop_commmmmute` (`main.tex:1040-1075`): for any product of atoms `I` having no
star-atom `B^*` with `a ∈ B`, and `K = Σ(I) ∪ {ε}`, the quotient set operator and substitution
commute: `ℛ(I^{a ← K}) = (·)^{a ← K} '' ℛ(I)`. -/
theorem quotientSet_singleSubst_comm [DecidableEq α] {a : α} {I : AtomProduct α}
    (hno : HasNoStarContaining a I) :
    let K := alphabetPlusEps (AtomProduct.eval I)
    quotientSet (singleSubst a K (AtomProduct.eval I)) =
      (singleSubst a K) '' quotientSet (AtomProduct.eval I) :=
  quotientSet_singleSubst_comm_set a (langAlphabet (AtomProduct.eval I))
    I.length I le_rfl hno le_rfl

/-- Sharp Lemma `lemme_R_rho` (`main.tex:1006-1038`) for a leading letter-atom `α₀ = c + ε`:
`ℛ(α₀ I') = {α₀ I'} ∪ ℛ(I')` and `ℛ(ρ(α₀ I')) = {ρ(α₀ I')} ∪ ℛ(ρ(I'))`. -/
theorem quotientSet_letterCons_eq [DecidableEq α] (a c : α) (I' : AtomProduct α) :
    let I : AtomProduct α := Atom.letter c :: I'
    let K := alphabetPlusEps (AtomProduct.eval I)
    quotientSet (AtomProduct.eval I) =
        insert (AtomProduct.eval I) (quotientSet (AtomProduct.eval I')) ∧
      quotientSet (singleSubst a K (AtomProduct.eval I)) =
        insert (singleSubst a K (AtomProduct.eval I))
          (quotientSet (singleSubst a K (AtomProduct.eval I'))) := by
  intro I K
  have hIc : (AtomProduct.eval I).leftQuotient [c] = AtomProduct.eval I' := by
    rw [AtomProduct.eval_cons,
      leftQuotient_mul_char_of_isDownwardClosed (Atom.isDownwardClosed_eval (.letter c))
        ⟨[], Atom.nil_mem_eval _⟩, leftQuotient_atom_letter_eq_one, one_mul]
    apply le_antisymm
    · intro y hy; rcases hy with hy | hy
      · exact hy
      · have hy' : y ∈ (AtomProduct.eval I').leftQuotient [c] := hy
        rw [Language.mem_leftQuotient] at hy'
        exact isDownwardClosed_iff.mp (AtomProduct.isDownwardClosed_eval I')
          (List.sublist_cons_self c y) hy'
    · intro y hy; exact Or.inl hy
  have h1 : quotientSet (AtomProduct.eval I) =
      insert (AtomProduct.eval I) (quotientSet (AtomProduct.eval I')) := by
    ext R
    simp only [Set.mem_insert_iff]
    constructor
    · intro hR
      rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
      cases x with
      | nil => left; simp
      | cons d xs =>
        right
        have hstep : (AtomProduct.eval I).leftQuotient (d :: xs) =
            ((AtomProduct.eval I).leftQuotient [d]).leftQuotient xs := by
          ext y; simp [Language.mem_leftQuotient]
        rw [hstep]
        by_cases hcd : c = d
        · subst hcd; rw [hIc]; exact mem_quotientSet.mpr ⟨xs, rfl⟩
        · have hId : (AtomProduct.eval I).leftQuotient [d] =
              (AtomProduct.eval I').leftQuotient [d] := by
            rw [AtomProduct.eval_cons,
              leftQuotient_mul_char_of_isDownwardClosed (Atom.isDownwardClosed_eval (.letter c))
                ⟨[], Atom.nil_mem_eval _⟩, leftQuotient_atom_letter_eq_zero hcd, zero_mul,
              zero_add]
          rw [hId]
          exact mem_quotientSet.mpr ⟨d :: xs, by ext y; simp [Language.mem_leftQuotient]⟩
    · rintro (rfl | hR')
      · exact self_mem_quotientSet _
      · rcases mem_quotientSet.mp hR' with ⟨x, rfl⟩
        exact mem_quotientSet.mpr ⟨c :: x, by rw [← hIc]; ext y; simp [Language.mem_leftQuotient]⟩
  refine ⟨h1, ?_⟩
  have hKS_dc : IsDownwardClosed K :=
    isDownwardClosed_setPlusEps (langAlphabet (AtomProduct.eval I))
  have hcI : c ∈ langAlphabet (AtomProduct.eval I) :=
    mem_langAlphabet.mpr ⟨[c], by
      rw [AtomProduct.eval_cons, Atom.eval_letter]
      exact ⟨[c], Or.inl rfl, [], AtomProduct.nil_mem_eval I', rfl⟩,
      List.mem_cons_self⟩
  have hρc : (singleSubst a K (AtomProduct.eval I)).leftQuotient [c] =
      singleSubst a K (AtomProduct.eval I') := by
    rw [AtomProduct.eval_cons, singleSubst_mul]
    have hα : singleSubst a K (Atom.eval (.letter c)) =
        if c = a then K else Atom.eval (.letter c) := by
      rw [Atom.eval_letter, singleSubst_add, singleSubst_singleton, singleSubst_one,
        substWord_singleton]
      split_ifs with hca
      · apply le_antisymm
        · intro y hy; rcases hy with hy | hy
          · exact hy
          · exact Or.inl hy
        · intro y hy; exact Or.inl hy
      · rfl
    rw [hα]
    have hdc1 : IsDownwardClosed (if c = a then K else Atom.eval (.letter c)) := by
      split_ifs
      · exact hKS_dc
      · exact Atom.isDownwardClosed_eval (.letter c)
    have hne1 : ∃ w, w ∈ (if c = a then K else Atom.eval (.letter c)) := by
      split_ifs
      · exact ⟨[], Or.inl rfl⟩
      · exact ⟨[], Atom.nil_mem_eval _⟩
    rw [leftQuotient_mul_char_of_isDownwardClosed hdc1 hne1]
    have hq1 : (if c = a then K else Atom.eval (.letter c)).leftQuotient [c] = 1 := by
      split_ifs with hca
      · exact leftQuotient_setPlusEps_char_of_mem hcI
      · exact leftQuotient_atom_letter_eq_one c
    rw [hq1, one_mul]
    apply le_antisymm
    · intro y hy; rcases hy with hy | hy
      · exact hy
      · exact le_of_mem_quotientSet_of_isDownwardClosed
          (isDownwardClosed_singleSubst (AtomProduct.isDownwardClosed_eval I') hKS_dc a)
          (mem_quotientSet.mpr ⟨[c], rfl⟩) hy
    · intro y hy; exact Or.inl hy
  classical
  ext R
  simp only [Set.mem_insert_iff]
  constructor
  · intro hR
    rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
    cases x with
    | nil => left; simp
    | cons d xs =>
      right
      have hstep : (singleSubst a K (AtomProduct.eval I)).leftQuotient (d :: xs) =
          ((singleSubst a K (AtomProduct.eval I)).leftQuotient [d]).leftQuotient xs := by
        ext y; simp [Language.mem_leftQuotient]
      rw [hstep]
      have hρd : (singleSubst a K (AtomProduct.eval I)).leftQuotient [d] =
          if (c = a ∧ d ∈ langAlphabet (AtomProduct.eval I)) ∨ (c ≠ a ∧ c = d) then
            singleSubst a K (AtomProduct.eval I')
          else (singleSubst a K (AtomProduct.eval I')).leftQuotient [d] := by
        rw [AtomProduct.eval_cons, singleSubst_mul]
        have hα : singleSubst a K (Atom.eval (.letter c)) =
            if c = a then K else Atom.eval (.letter c) := by
          rw [Atom.eval_letter, singleSubst_add, singleSubst_singleton, singleSubst_one,
            substWord_singleton]
          split_ifs with hca
          · apply le_antisymm
            · intro y hy; rcases hy with hy | hy
              · exact hy
              · exact Or.inl hy
            · intro y hy; exact Or.inl hy
          · rfl
        rw [hα]
        have hdc1 : IsDownwardClosed (if c = a then K else Atom.eval (.letter c)) := by
          split_ifs
          · exact hKS_dc
          · exact Atom.isDownwardClosed_eval (.letter c)
        have hne1 : ∃ w, w ∈ (if c = a then K else Atom.eval (.letter c)) := by
          split_ifs
          · exact ⟨[], Or.inl rfl⟩
          · exact ⟨[], Atom.nil_mem_eval _⟩
        rw [leftQuotient_mul_char_of_isDownwardClosed hdc1 hne1]
        by_cases hca : c = a
        · subst hca
          simp only [↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false]
          split_ifs with hdI
          · have hKd : K.leftQuotient [d] = 1 :=
              leftQuotient_setPlusEps_char_of_mem (by rw [AtomProduct.eval_cons]; exact hdI)
            rw [hKd, one_mul]
            apply le_antisymm
            · intro y hy; rcases hy with hy | hy
              · exact hy
              · exact le_of_mem_quotientSet_of_isDownwardClosed
                  (isDownwardClosed_singleSubst (AtomProduct.isDownwardClosed_eval I') hKS_dc c)
                  (mem_quotientSet.mpr ⟨[d], rfl⟩) hy
            · intro y hy; exact Or.inl hy
          · have hKd : K.leftQuotient [d] = 0 :=
              leftQuotient_setPlusEps_char_of_notMem (by rw [AtomProduct.eval_cons]; exact hdI)
            rw [hKd, zero_mul, zero_add]
        · simp only [hca, ↓reduceIte, false_and, false_or, ne_eq, not_false_eq_true, true_and]
          split_ifs with hcd
          · subst hcd
            rw [leftQuotient_atom_letter_eq_one, one_mul]
            apply le_antisymm
            · intro y hy; rcases hy with hy | hy
              · exact hy
              · exact le_of_mem_quotientSet_of_isDownwardClosed
                  (isDownwardClosed_singleSubst (AtomProduct.isDownwardClosed_eval I') hKS_dc a)
                  (mem_quotientSet.mpr ⟨[c], rfl⟩) hy
            · intro y hy; exact Or.inl hy
          · rw [leftQuotient_atom_letter_eq_zero hcd, zero_mul, zero_add]
      rw [hρd]
      split_ifs
      · exact mem_quotientSet.mpr ⟨xs, rfl⟩
      · exact mem_quotientSet.mpr ⟨d :: xs, by ext y; simp [Language.mem_leftQuotient]⟩
  · rintro (rfl | hR')
    · exact self_mem_quotientSet _
    · rcases mem_quotientSet.mp hR' with ⟨x, rfl⟩
      exact mem_quotientSet.mpr ⟨c :: x, by rw [← hρc]; ext y; simp [Language.mem_leftQuotient]⟩

/-- Case-1 counterexample to Lemma `lemme_R_rho` (`main.tex:1006-1013`) when `α₀ = B^*` is a
star-atom (even with `a ∉ B`): for `I = {1}^* (2 + ε)` on `Fin 3` (`a = 0`), `I' = 2 + ε` is in
`ℛ(I') \ ℛ(I)` and `ρ(I')` is in `ℛ(ρ(I')) \ ℛ(ρ(I))`. -/
theorem lemme_R_rho_counterexample :
    let a : Fin 3 := 0
    let I' : AtomProduct (Fin 3) := [.letter 2]
    let I : AtomProduct (Fin 3) := .star {1} :: I'
    let K := alphabetPlusEps (AtomProduct.eval I)
    HasNoStarContaining a I ∧
      AtomProduct.eval I' ∈ quotientSet (AtomProduct.eval I') ∧
      AtomProduct.eval I' ∉ quotientSet (AtomProduct.eval I) ∧
      singleSubst a K (AtomProduct.eval I') ∈
        quotientSet (singleSubst a K (AtomProduct.eval I')) ∧
      singleSubst a K (AtomProduct.eval I') ∉
        quotientSet (singleSubst a K (AtomProduct.eval I)) := by
  intro a I' I K
  have hno : HasNoStarContaining a I := by
    intro B hB
    simp only [I, I', List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with h | h
    · cases h; intro h0; dsimp only [a] at h0; cases h0
    · cases h
  have hnot_I : AtomProduct.eval I' ∉ quotientSet (AtomProduct.eval I) := by
    intro hmem
    rcases mem_quotientSet.mp hmem with ⟨x, hx⟩
    by_cases h2 : (2 : Fin 3) ∈ x
    · have h2_in : ([2] : List (Fin 3)) ∈ AtomProduct.eval I' := by
        simp only [I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Atom.eval_letter,
          Language.mem_add]
        exact Or.inl rfl
      rw [← hx, Language.mem_leftQuotient] at h2_in
      simp only [I, I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
        Atom.mem_eval_star, Atom.eval_letter, Language.mem_add, Language.mem_one] at h2_in
      rcases h2_in with ⟨u, hu, v, hv, huv⟩
      have hcnt : (x ++ [2]).count (2 : Fin 3) ≥ 2 := by
        rw [List.count_append, List.count_singleton_self]
        have := List.count_pos_iff.mpr h2; omega
      have hu2 : u.count (2 : Fin 3) = 0 := List.count_eq_zero.mpr fun h ↦ by
        have := hu 2 h; cases this
      have hv2 : v.count (2 : Fin 3) ≤ 1 := by
        rcases hv with h | rfl
        · have h' : v = [2] := h; subst h'; decide
        · decide
      have hsum : (x ++ [2]).count (2 : Fin 3) = u.count (2 : Fin 3) + v.count (2 : Fin 3) := by
        rw [← huv, List.count_append]
      omega
    · by_cases h0 : (0 : Fin 3) ∈ x
      · have hnil : ([] : List (Fin 3)) ∈ AtomProduct.eval I' := AtomProduct.nil_mem_eval I'
        rw [← hx, Language.mem_leftQuotient] at hnil
        simp only [I, I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
          Atom.mem_eval_star, Atom.eval_letter, Language.mem_add, Language.mem_one,
          List.append_nil] at hnil
        rcases hnil with ⟨u, hu, v, hv, huv⟩
        have h0uv : (0 : Fin 3) ∈ u ++ v := huv ▸ h0
        rcases List.mem_append.mp h0uv with h0u | h0v
        · have := hu 0 h0u; cases this
        · rcases hv with h | rfl
          · have h' : v = [2] := h; subst h'; simp at h0v
          · cases h0v
      · have h1_in : ([1] : List (Fin 3)) ∈ (AtomProduct.eval I).leftQuotient x := by
          rw [Language.mem_leftQuotient]
          simp only [I, I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
            Atom.mem_eval_star, Atom.eval_letter, Language.mem_add, Language.mem_one]
          refine ⟨x ++ [1], fun c hc ↦ ?_, [], Or.inr rfl, by simp⟩
          rcases List.mem_append.mp hc with hcx | hc1
          · fin_cases c
            · exact absurd hcx h0
            · exact Set.mem_singleton 1
            · exact absurd hcx h2
          · rw [List.mem_singleton.mp hc1]; exact Set.mem_singleton 1
        rw [hx] at h1_in
        simp only [I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Atom.eval_letter,
          Language.mem_add, Language.mem_one] at h1_in
        rcases h1_in with h | h
        · have h' : ([1] : List (Fin 3)) = [2] := h; cases h'
        · cases h
  have haI : a ∉ langAlphabet (AtomProduct.eval I) := by
    intro h
    rcases mem_langAlphabet.mp h with ⟨w, hw, h0w⟩
    simp only [I, I', AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
      Atom.mem_eval_star, Atom.eval_letter, Language.mem_add, Language.mem_one] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    rcases List.mem_append.mp h0w with h0u | h0v
    · have := hu 0 h0u; cases this
    · rcases hv with h | rfl
      · have h' : v = [2] := h; subst h'; simp [a] at h0v
      · cases h0v
  have haI' : a ∉ langAlphabet (AtomProduct.eval I') := fun h ↦
    haI (by rcases mem_langAlphabet.mp h with ⟨w, hw, h0w⟩
            exact mem_langAlphabet.mpr
              ⟨w, AtomProduct.eval_le_of_isSuffix (List.suffix_cons _ _) hw, h0w⟩)
  have hρI : singleSubst a K (AtomProduct.eval I) = AtomProduct.eval I :=
    singleSubst_eq_self_of_not_mem_langAlphabet haI K
  have hρI' : singleSubst a K (AtomProduct.eval I') = AtomProduct.eval I' :=
    singleSubst_eq_self_of_not_mem_langAlphabet haI' K
  refine ⟨hno, self_mem_quotientSet _, hnot_I, by rw [hρI']; exact self_mem_quotientSet _,
    by rw [hρI, hρI']; exact hnot_I⟩

/-- Remark (`main.tex:1078-1083`): pointwise commutation `ρ(I / x) = ρ(I) / x` fails even for
`I = ↓(abc)` (`[0, 1, 2]` on `Fin 3`, `a = 0`, `x = [1]`), while global set commutation holds. -/
theorem example_not_pointwise_comm :
    let a : Fin 3 := 0
    let b : Fin 3 := 1
    let c : Fin 3 := 2
    let I : AtomProduct (Fin 3) := [.letter a, .letter b, .letter c]
    let K := alphabetPlusEps (AtomProduct.eval I)
    singleSubst a K ((AtomProduct.eval I).leftQuotient [b]) ≠
        (singleSubst a K (AtomProduct.eval I)).leftQuotient [b] ∧
      quotientSet (singleSubst a K (AtomProduct.eval I)) =
        (singleSubst a K) '' quotientSet (AtomProduct.eval I) := by
  intro a b c I K
  have hno : HasNoStarContaining a I := by
    intro B hB; simp [I] at hB
  refine ⟨?_, quotientSet_singleSubst_comm hno⟩
  intro hEq
  -- `[b, c]` belongs to `(singleSubst a K I.eval) / [b]` (matching first `b` to `K`),
  -- but NOT to `singleSubst a K (I.eval / [b])` (since `I.eval / [b] = ↓([c])` has length ≤ 1!).
  have hmemR : [b, c] ∈ (singleSubst a K (AtomProduct.eval I)).leftQuotient [b] := by
    rw [Language.mem_leftQuotient]
    refine mem_singleSubst.mpr ⟨[a, b, c], ?_, ?_⟩
    · simp only [I, AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
        Atom.eval_letter, Language.mem_add]
      exact ⟨[a], Or.inl rfl, [b, c], ⟨[b], Or.inl rfl, [c], Or.inl rfl, rfl⟩, rfl⟩
    · rw [substWord_cons, substWord_cons, substWord_singleton, Language.mem_mul]
      have hbK : [b] ∈ K := mem_alphabetPlusEps.mpr (Or.inr ⟨b,
        mem_langAlphabet.mpr ⟨[a, b, c], by
          simp only [I, AtomProduct.eval_cons, AtomProduct.eval_nil, mul_one, Language.mem_mul,
            Atom.eval_letter, Language.mem_add]
          exact ⟨[a], Or.inl rfl, [b, c], ⟨[b], Or.inl rfl, [c], Or.inl rfl, rfl⟩, rfl⟩,
          by simp⟩, rfl⟩)
      refine ⟨[b], by simp [hbK], [b, c], ?_, rfl⟩
      rw [Language.mem_mul]
      exact ⟨[b], by simp [a, b], [c], by simp [a, c], rfl⟩
  rw [← hEq] at hmemR
  rcases mem_singleSubst.mp hmemR with ⟨w, hw, hzw⟩
  rw [Language.mem_leftQuotient] at hw
  -- Every word in `I.eval / [b]` is a subword of `[c]`, hence has length ≤ 1 and contains no `a`.
  have hIeval : AtomProduct.eval I = downClosure ({[a, b, c]} : Language (Fin 3)) :=
    atomProduct_eval_map_letter [a, b, c]
  rw [hIeval, mem_downClosure_singleton] at hw
  have hwc : w <+ [c] := by
    dsimp only [a, b, c] at hw ⊢
    cases hw with
    | cons _ h' =>
      cases h' with
      | cons _ h'' =>
        cases h'' with
        | cons _ h''' => cases h'''
      | cons_cons _ h'' => exact h''
  have hwcases : w = [] ∨ w = [c] := by
    cases hwc with
    | cons _ h => exact Or.inl (List.sublist_nil.mp h)
    | cons_cons _ h => rw [List.sublist_nil.mp h]; exact Or.inr rfl
  rcases hwcases with rfl | rfl
  · rw [substWord_nil, Language.mem_one] at hzw; cases hzw
  · rw [substWord_singleton] at hzw
    simp only [show c ≠ a by decide, ↓reduceIte] at hzw
    have h' : ([b, c] : List (Fin 3)) = [c] := hzw
    dsimp only [b, c] at h'
    cases h'

/-- Proposition (`main.tex:1093-1112`): for any word `w` and letter `a`,
`κ(↓(w)^{a ← Σ(w)}) ≤ κ(↓(w))` (and equally for `K = Σ(w) ∪ {ε}`). -/
theorem quotientComplexity_singleSubst_downClosure_alphabet_le [DecidableEq α]
    (w : List α) (a : α) :
    quotientComplexity
        (singleSubst a (alphabetCharLang (downClosure ({w} : Language α)))
          (downClosure ({w} : Language α))) ≤
      quotientComplexity (downClosure ({w} : Language α)) := by
  have heqK : singleSubst a (alphabetCharLang (downClosure ({w} : Language α)))
        (downClosure ({w} : Language α)) =
      singleSubst a (alphabetPlusEps (downClosure ({w} : Language α)))
        (downClosure ({w} : Language α)) := by
    rw [alphabetPlusEps_eq_add_one, singleSubst_add_one_eq (isDownwardClosed_downClosure _)]
  rw [heqK]
  let I : AtomProduct α := w.map Atom.letter
  have hIeval : AtomProduct.eval I = downClosure ({w} : Language α) :=
    atomProduct_eval_map_letter w
  have hno : HasNoStarContaining a I := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨c, -, hc⟩
    cases hc
  rw [← hIeval, quotientComplexity_eq_ncard, quotientComplexity_eq_ncard,
    quotientSet_singleSubst_comm hno]
  have hfin : (quotientSet (AtomProduct.eval I)).Finite := by
    rw [hIeval]
    exact finite_quotientSet_of_isRegular (isRegular_downClosure_singleton w)
  exact Set.ncard_image_le hfin

end Papers.arxiv_2407_10355

end
