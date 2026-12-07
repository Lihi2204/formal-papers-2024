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

public import Papers.arxiv_2410_15563.MainConstructionStep1
public import Papers.arxiv_2410_15563.MonotoneSolovay
public import Papers.arxiv_2410_15563.PiecewiseLinear

import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Data.List.Sort

/-!
# Main Construction Step 2: Chain Tuples `P(q, n)`, Function `f(q, n)`, and Claim 2

Formalizes Step 2 of Section 3 and Claim 2 of Ivan Titov, *Variants of
Solovay reducibility* (`arXiv:2410.15563v3`) under standard Lean axioms:

- **Stage chains & `P(r, n)`**: `IsValidChainAtStage`, `isValidChainAtStage_union`,
  `stageIdxCandidates`, `stageChainCandidates`, `isValidChainAtStage_iff_stageChainCandidates`,
  `validChainBool`, `chainSearchDom`, `chainStopStage`, `chainP`, `partrec_chainP`.
- **Function `f(r, n)` & domains `D_β`, `D_b`**: `ratListMin`, `step2FVal`, `step2FStageVal`,
  `step2F`, `partrec_step2F`, `step2F_eq_map_chainP`, `domainDBeta`, `domainDb`.
- **Claim 2**: `step2F_dom_of_lt_maxDomThreshold`, `step2F_dom_of_mem_domainDb`,
  `step2F_lt_alpha_add_of_mem_domainDBeta`, `chainP_subset_of_lt`, `step2F_second_arg_lipschitz`,
  `step2F_first_arg_lipschitz`, and `step2F_solovay_bound`.

## Main declarations

- `Papers.arxiv_2410_15563.IsValidChainAtStage`, `Papers.arxiv_2410_15563.chainP`,
  `Papers.arxiv_2410_15563.partrec_chainP`, `Papers.arxiv_2410_15563.step2F`,
  `Papers.arxiv_2410_15563.partrec_step2F`, `Papers.arxiv_2410_15563.domainDBeta`,
  `Papers.arxiv_2410_15563.domainDb`.
- `Papers.arxiv_2410_15563.step2F_dom_of_lt_maxDomThreshold`,
  `Papers.arxiv_2410_15563.step2F_dom_of_mem_domainDb`,
  `Papers.arxiv_2410_15563.step2F_lt_alpha_add_of_mem_domainDBeta`,
  `Papers.arxiv_2410_15563.chainP_subset_of_lt`,
  `Papers.arxiv_2410_15563.step2F_second_arg_lipschitz`,
  `Papers.arxiv_2410_15563.step2F_first_arg_lipschitz`,
  `Papers.arxiv_2410_15563.step2F_solovay_bound`,
  `Papers.arxiv_2410_15563.counterexample_step2F_strict_first_arg`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`, Section 3, L630--686):
  - Stage chains (`(24)`--`(25)`, `\eqref{eq:P(q,n)-from-0-to-k}`--`\eqref{eq:P(q,n)-k}`):
    `IsValidChainAtStage`, `chainP`, `partrec_chainP`.
  - Step-2 function $f(r, n)$ and domains $D_\beta, D_b$: `step2F`, `partrec_step2F`,
    `domainDBeta`, `domainDb`.
  - Claim `\label{second-claim}` (`(26)`--`(32)`): `\eqref{eq:f-covers-0-b}` (`(26)`:
    `step2F_dom_of_lt_maxDomThreshold`), `\eqref{eq:f-is-defined-on-D-b}` (`(27)`:
    `step2F_dom_of_mem_domainDb`), `\eqref{eq:f-is-not-so-far-from-alpha}` (`(28)`:
    `step2F_lt_alpha_add_of_mem_domainDBeta`), `\eqref{eq:P-subset}` (`(29)`:
    `chainP_subset_of_lt`), `\eqref{eq:L-second-argument}` (`(30)`:
    `step2F_second_arg_lipschitz`), `\eqref{eq:L-first-argument}` (`(31)`:
    `step2F_first_arg_lipschitz`), and `\eqref{eq:f-has-Solovay-property}` (`(32)`:
    `step2F_solovay_bound`).

## Formalization Notes

- In `arXiv:2410.15563v3`, Claim 2 `\eqref{eq:L-first-argument}` (`(31)`, `Artikel.tex` L681)
  writes strict inequality $f(q, n) - f(p, n) < d(q - p)$, which can attain equality when
  $0 \le p < q < 2^{-n}$ and $P(p, n) = P(q, n) = (0)$; `counterexample_step2F_strict_first_arg`
  witnesses equality for $\alpha = 1/2 \in (0, 1)$, $\beta \in (0, 1/2)$, and
  $0 \le r_1 = 1/8 < r_2 = 1/4 < 1$, while `step2F_first_arg_lipschitz` proves the sharp
  non-strict bound $\le 2^K (q - p)$. As in `(29)` and `(31)`, $p < q$ implicitly means
  $0 \le p < q$, and `(24)` (`Artikel.tex` L634) has a minor index typo writing
  $q_{i_n} - q_{i_{n-1}}$ for $q_{i_j} - q_{i_{j-1}}$.
-/

@[expose] public section
open scoped Topology
namespace Papers.arxiv_2410_15563
open Computability

section Step2Helpers
private lemma mem_rfind_bool_iff_step2 {p : ℕ → Bool} {n : ℕ} :
    n ∈ Nat.rfind (fun k ↦ Part.some (p k)) ↔ p n = true ∧ ∀ m < n, p m = false := by
  rw [Nat.mem_rfind (p := fun k ↦ Part.some (p k))]; simp only [Part.mem_some_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun m hm ↦ (h2 hm).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun {m} hm ↦ (h2 m hm).symm⟩⟩
private lemma computable_ratEqBool_step2 : Computable₂ (fun p q : ℚ ↦ decide (p = q)) :=
  Computable₂.mk <| (Primrec.eq.decide.to_comp.comp
    (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    fun p ↦ by simp [Encodable.encode_inj]
/-- Minimum of a rational list, returning `0` on `[]`. -/
def ratListMin : List ℚ → ℚ
  | [] => 0
  | [x] => x
  | x :: y :: xs => Min.min x (ratListMin (y :: xs))
section
open Computable
private lemma computable_ratMin : Computable₂ (Min.min : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (cond (computable_ratLe_bool.comp fst snd) fst snd).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]
private lemma computable_orderedInsertRat :
    Computable₂ (List.orderedInsert (· ≤ ·) : ℚ → List ℚ → List ℚ) := by
  let op : ℚ × ℚ → List ℚ × Option (List ℚ) → List ℚ × Option (List ℚ) := fun ab s ↦
    (ab.2 :: s.1, some (_root_.cond (decide (ab.1 ≤ ab.2)) (ab.1 :: ab.2 :: s.1)
      (ab.2 :: s.2.getD [ab.1])))
  have hop : Computable₂ op := Computable₂.mk <|
    (list_cons.comp (snd.comp fst) (fst.comp snd)).pair (option_some.comp
      (cond (computable_ratLe_bool.comp (fst.comp fst) (snd.comp fst))
        (list_cons.comp (fst.comp fst) (list_cons.comp (snd.comp fst) (fst.comp snd)))
        (list_cons.comp (snd.comp fst)
          (option_getD (snd.comp snd) (list_cons.comp (fst.comp fst) (const []))))))
  refine Computable₂.mk <| (option_getD (snd.comp ((list_foldr hop ([], none)).comp
    (list_map snd ((fst.comp fst).pair snd).to₂))) (list_cons.comp fst (const []))).of_eq
    fun ⟨a, L⟩ ↦ ?_
  suffices (L.map fun b ↦ (a, b)).foldr op ([], none) =
      (L, if L = [] then none else some (List.orderedInsert (· ≤ ·) a L)) by
    dsimp only; rw [this]; cases L <;> simp
  induction L with
  | nil => rfl
  | cons b tl ih =>
    rw [List.map_cons, List.foldr_cons, ih]; dsimp only [op]
    cases tl <;> by_cases h : a ≤ b <;> simp [h]
private lemma computable_insertionSortRat :
    Computable (List.insertionSort (· ≤ ·) : List ℚ → List ℚ) :=
  (list_foldr computable_orderedInsertRat []).of_eq fun L ↦ by
    induction L with | nil => simp | cons _ _ ih => simp [← ih]
private lemma computable_ratListMin : Computable ratListMin := by
  let op : ℚ → Option ℚ → Option ℚ := fun x o ↦ some (Option.casesOn o x (Min.min x))
  have hop : Computable₂ op := Computable₂.mk <| option_some.comp
    (option_casesOn snd fst (computable_ratMin.comp (fst.comp fst) snd).to₂)
  refine (option_getD (list_foldr hop none) (const 0)).of_eq fun L ↦ ?_
  suffices L.foldr op none = if L = [] then none else some (ratListMin L) by
    rw [this]; cases L <;> rfl
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih]; cases xs <;> rfl
end
private lemma ratListMin_le_of_mem {L : List ℚ} {x : ℚ} (hx : x ∈ L) : ratListMin L ≤ x := by
  induction L with
  | nil => simp at hx
  | cons a tl ih => cases tl with
    | nil => rcases List.mem_singleton.mp hx with rfl; exact le_rfl
    | cons _ _ =>
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ min_le_left _ _)
        fun h ↦ (min_le_right _ _).trans (ih h)
private lemma exists_mem_ratListMin_eq {L : List ℚ} (hne : L ≠ []) :
    ∃ x ∈ L, ratListMin L = x := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a tl ih => cases tl with
    | nil => exact ⟨a, List.mem_cons_self, rfl⟩
    | cons b tl' =>
      obtain ⟨y, hy, heq⟩ := ih (List.cons_ne_nil b tl')
      exact (le_total a (ratListMin (b :: tl'))).elim
        (fun h ↦ ⟨a, List.mem_cons_self, min_eq_left h⟩)
        fun h ↦ ⟨y, List.mem_cons_of_mem a hy, (min_eq_right h).trans heq⟩
private lemma ratListMin_eq_of_mem_iff {L₁ L₂ : List ℚ} (h : ∀ x : ℚ, x ∈ L₁ ↔ x ∈ L₂) :
    ratListMin L₁ = ratListMin L₂ := by
  cases L₁ with
  | nil => cases L₂ with
    | nil => rfl
    | cons b _ => exact False.elim ((List.not_mem_nil (a := b)) ((h b).mpr List.mem_cons_self))
  | cons a xs =>
    have hne₂ : L₂ ≠ [] := fun hnil ↦ List.not_mem_nil (hnil ▸ (h a).mp List.mem_cons_self)
    obtain ⟨x₁, hx₁, heq₁⟩ := exists_mem_ratListMin_eq (List.cons_ne_nil a xs)
    obtain ⟨x₂, hx₂, heq₂⟩ := exists_mem_ratListMin_eq hne₂
    exact le_antisymm (heq₂ ▸ ratListMin_le_of_mem ((h x₂).mpr hx₂))
      (heq₁ ▸ ratListMin_le_of_mem ((h x₁).mp hx₁))
private lemma getElem_zero_eq_of_head? {L : List ℚ} (hne : L ≠ []) {a : ℚ}
    (hhd : L.head? = some a) : L[0]'(List.length_pos_of_ne_nil hne) = a := by
  cases L with | nil => exact (hne rfl).elim | cons _ _ => simpa using hhd
private lemma head_le_of_pairwise_lt {L : List ℚ} {a x : ℚ}
    (hhd : L.head? = some a) (hp : L.Pairwise (· < ·)) (hx : x ∈ L) : a ≤ x := by
  cases L with
  | nil => simp at hhd
  | cons _ _ =>
    rcases Option.some.inj hhd with rfl
    exact (List.mem_cons.mp hx).elim (fun h ↦ h.ge) fun h ↦ ((List.pairwise_cons.mp hp).1 x h).le
private lemma le_getLast_of_pairwise_lt {L : List ℚ} (hne : L ≠ [])
    (hp : L.Pairwise (· < ·)) {x : ℚ} (hx : x ∈ L) : x ≤ L.getLast hne := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; rw [List.getLast_eq_getElem]
  exact (eq_or_lt_of_le (Nat.le_sub_one_of_lt hk)).elim (fun h ↦ by simp [h])
    fun hlt ↦ (List.pairwise_iff_getElem.mp hp k (L.length - 1) hk (by omega) hlt).le
private lemma exists_adj_of_not_first_last {P : List ℚ} (hne : P ≠ []) (pred : ℚ → Prop)
    (h0 : ¬ pred (P[0]'(List.length_pos_of_ne_nil hne))) (hlast : pred (P.getLast hne)) :
    ∃ (m : ℕ) (hm : m + 1 < P.length), ¬ pred P[m] ∧ pred P[m + 1] := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < P.length, pred P[k] :=
    ⟨P.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos,
      by simpa [List.getLast_eq_getElem] using hlast⟩
  let k := Nat.find hex
  have hk_len : k < P.length := (Nat.find_spec hex).1
  have hk_p : pred P[k] := (Nat.find_spec hex).2
  have hk_ne : k ≠ 0 := fun hk0 ↦ h0 (by simpa [hk0] using hk_p)
  have hmin := Nat.find_min hex (show k - 1 < k by omega)
  have hidx : k - 1 + 1 = k := by omega
  exact ⟨k - 1, by omega, fun hm ↦ hmin ⟨by omega, hm⟩, by simpa [hidx] using hk_p⟩
private lemma pairwise_lt_iff_adj (L : List ℚ) :
    L.Pairwise (· < ·) ↔ ∀ (j : ℕ) (hj : j + 1 < L.length), L[j] < L[j + 1] := by
  rw [List.pairwise_iff_getElem]
  refine ⟨fun h j hj ↦ h j (j + 1) (by omega) hj (Nat.lt_succ_self j), fun h i k hi hk hik ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
  induction d with
  | zero => simpa using h i hk
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans
      (by simpa [Nat.add_assoc] using h (i + 1 + d) (by simpa [Nat.add_assoc] using hk))
private lemma not_between_adj_of_pairwise_lt {L : List ℚ} (hp : L.Pairwise (· < ·))
    {j : ℕ} (hj : j + 1 < L.length) {w : ℚ} (hw : w ∈ L) (hgt : L[j] < w) : L[j + 1] ≤ w := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
  have hp_idx := List.pairwise_iff_getElem.mp hp
  rcases lt_trichotomy m (j + 1) with hlt | rfl | hgt_idx
  · exact (eq_or_lt_of_le (Nat.le_of_lt_succ hlt)).elim
      (fun h ↦ by subst h; exact absurd hgt (lt_irrefl _))
      fun hlt' ↦ absurd (hp_idx m j hm (by omega) hlt') (not_lt_of_gt hgt)
  · exact le_rfl
  · exact (hp_idx (j + 1) m hj hm hgt_idx).le
end Step2Helpers

section StageChains
/-- Valid $2^{-n}$-chain $P$ up to $r$ at enumeration stage $t$, starting at $0$, strictly
increasing with consecutive steps $< 2^{-n}$, and ending within $2^{-n}$ below $r$. -/
def IsValidChainAtStage (q : ℕ → ℚ) (r : ℚ) (n t : ℕ) (P : List ℚ) : Prop :=
  P ≠ [] ∧ P.head? = some 0 ∧ P.Pairwise (· < ·) ∧ (∀ p ∈ P, ∃ i ≤ t, q i = p) ∧
  (∀ (j : ℕ) (hj : j + 1 < P.length), P[j + 1] - P[j] < (2 : ℚ) ^ (-(n : ℤ))) ∧
  (∀ p ∈ P.getLast?, 0 ≤ r - p ∧ r - p < (2 : ℚ) ^ (-(n : ℤ)))
/-- Definitional equality for `IsValidChainAtStage`. -/
theorem isValidChainAtStage_def (q : ℕ → ℚ) (r : ℚ) (n t : ℕ) (P : List ℚ) :
    IsValidChainAtStage q r n t P =
      (P ≠ [] ∧ P.head? = some 0 ∧ P.Pairwise (· < ·) ∧ (∀ p ∈ P, ∃ i ≤ t, q i = p) ∧
        (∀ (j : ℕ) (hj : j + 1 < P.length), P[j + 1] - P[j] < (2 : ℚ) ^ (-(n : ℤ))) ∧
        (∀ p ∈ P.getLast?, 0 ≤ r - p ∧ r - p < (2 : ℚ) ^ (-(n : ℤ)))) := rfl
/-- Unfolding equivalence for `IsValidChainAtStage`. -/
@[simp, grind =] theorem isValidChainAtStage_iff {q : ℕ → ℚ} {r : ℚ} {n t : ℕ} {P : List ℚ} :
    IsValidChainAtStage q r n t P ↔
      P ≠ [] ∧ P.head? = some 0 ∧ P.Pairwise (· < ·) ∧ (∀ p ∈ P, ∃ i ≤ t, q i = p) ∧
        (∀ (j : ℕ) (hj : j + 1 < P.length), P[j + 1] - P[j] < (2 : ℚ) ^ (-(n : ℤ))) ∧
        (∀ p ∈ P.getLast?, 0 ≤ r - p ∧ r - p < (2 : ℚ) ^ (-(n : ℤ))) := Iff.rfl
/-- Every element of a valid chain at stage $t$ for $(r, n)$ lies in $[0, r]$. -/
theorem IsValidChainAtStage.bounds {q : ℕ → ℚ} {r : ℚ} {n t : ℕ} {P : List ℚ}
    (hP : IsValidChainAtStage q r n t P) {p : ℚ} (hp : p ∈ P) : 0 ≤ p ∧ p ≤ r := by
  obtain ⟨hne, hhd, hpair, _, _, hlast⟩ := hP
  have hm := Option.mem_def.mpr (List.getLast?_eq_some_getLast hne)
  exact ⟨head_le_of_pairwise_lt hhd hpair hp,
    by linarith [le_getLast_of_pairwise_lt hne hpair hp, (hlast _ hm).1]⟩
/-- Valid $2^{-n}$-chain $P$ up to $r$ covers any $x \in [0, r]$ within $< 2^{-n}$ from below. -/
theorem IsValidChainAtStage.exists_le_sub_lt {q : ℕ → ℚ} {r : ℚ} {n t : ℕ} {P : List ℚ}
    (hP : IsValidChainAtStage q r n t P) {x : ℚ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    ∃ p ∈ P, p ≤ x ∧ x - p < (2 : ℚ) ^ (-(n : ℤ)) := by
  obtain ⟨hne, hhd, _, _, hgap, hlast⟩ := hP
  rcases le_or_gt (P.getLast hne) x with hge | hlt
  · exact ⟨P.getLast hne, List.getLast_mem hne, hge,
      by linarith [(hlast _ (Option.mem_def.mpr (List.getLast?_eq_some_getLast hne))).2]⟩
  · have h0 : ¬ x < P[0]'(List.length_pos_of_ne_nil hne) :=
      not_lt_of_ge ((getElem_zero_eq_of_head? hne hhd).trans_le hx0)
    obtain ⟨m, hm, hle, _⟩ := exists_adj_of_not_first_last hne (x < ·) h0 hlt
    exact ⟨P[m], List.getElem_mem _, le_of_not_gt hle, by linarith [hgap m hm]⟩
private lemma isValidChainAtStage_of_truncated_superset {q : ℕ → ℚ} {r₁ r₂ : ℚ} {n t : ℕ}
    {P U : List ℚ} (hP : IsValidChainAtStage q r₂ n t P) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hU_pair : U.Pairwise (· < ·)) (hPU : ∀ p ∈ P, p ≤ r₁ → p ∈ U)
    (hU_mem : ∀ u ∈ U, (∃ i ≤ t, q i = u) ∧ 0 ≤ u ∧ u ≤ r₁) :
    IsValidChainAtStage q r₁ n t U := by
  have h0U : (0 : ℚ) ∈ U := hPU 0 (List.mem_of_mem_head? hP.2.1) hr₁
  have hneU : U ≠ [] := List.ne_nil_of_mem h0U
  have hneP : P ≠ [] := hP.1
  have hhdU : U.head? = some 0 := by
    cases hU : U with
    | nil => exact (hneU hU).elim
    | cons a _ => exact congrArg some (le_antisymm (head_le_of_pairwise_lt (by simp [hU]) hU_pair
        h0U) (hU_mem a (hU ▸ List.mem_cons_self)).2.1)
  refine ⟨hneU, hhdU, hU_pair, fun u hu ↦ (hU_mem u hu).1, fun j hj ↦ ?_, fun u hu ↦ ?_⟩
  · have hv_le : U[j + 1] ≤ r₁ := (hU_mem U[j + 1] (List.getElem_mem _)).2.2
    have hu_0 : 0 ≤ U[j] := (hU_mem U[j] (List.getElem_mem _)).2.1
    rcases le_or_gt (P.getLast hneP) U[j] with hge | hlt
    · linarith [(hP.2.2.2.2.2 _ (Option.mem_def.mpr (List.getLast?_eq_some_getLast hneP))).2]
    · have h0 : ¬ U[j] < P[0]'(List.length_pos_of_ne_nil hneP) :=
        not_lt_of_ge ((getElem_zero_eq_of_head? hneP hP.2.1).trans_le hu_0)
      obtain ⟨m, hm, hm_le, hm_gt⟩ := exists_adj_of_not_first_last hneP (U[j] < ·) h0 hlt
      rcases le_or_gt P[m + 1] r₁ with hm1_le | hm1_gt
      · linarith [not_between_adj_of_pairwise_lt hU_pair hj
          (hPU P[m + 1] (List.getElem_mem _) hm1_le) hm_gt, hP.2.2.2.2.1 m hm,
          le_of_not_gt hm_le]
      · linarith [hP.2.2.2.2.1 m hm, hv_le, le_of_not_gt hm_le]
  · rw [Option.mem_def, List.getLast?_eq_some_getLast hneU, Option.some.injEq] at hu; subst hu
    obtain ⟨w, hwP, hw_le, hw_gap⟩ := hP.exists_le_sub_lt hr₁ hle
    have hw_last := le_getLast_of_pairwise_lt hneU hU_pair (hPU w hwP hw_le)
    exact ⟨by linarith [(hU_mem _ (List.getLast_mem hneU)).2.2], by linarith⟩
/-- Union-closure: the sorted deduplicated union of two valid chains at stage $t$ is valid. -/
theorem isValidChainAtStage_union {q : ℕ → ℚ} {r : ℚ} {n t : ℕ} {A B : List ℚ}
    (hA : IsValidChainAtStage q r n t A) (hB : IsValidChainAtStage q r n t B) :
    let U := (A ++ B).dedup.insertionSort (· ≤ ·)
    IsValidChainAtStage q r n t U ∧ (∀ p ∈ A, p ∈ U) ∧ (∀ p ∈ B, p ∈ U) := by
  intro U
  have hmemU : ∀ x : ℚ, x ∈ U ↔ x ∈ A ∨ x ∈ B := fun x ↦ by simp [U, List.mem_insertionSort]
  have hpairU : U.Pairwise (· < ·) := ((List.pairwise_insertionSort (· ≤ ·) _).and
    ((List.nodup_dedup (A ++ B)).perm (List.perm_insertionSort _ _).symm)).imp
    fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  refine ⟨isValidChainAtStage_of_truncated_superset hA
    (hA.bounds (List.mem_of_mem_head? hA.2.1)).2 le_rfl hpairU
    (fun p hp _ ↦ (hmemU p).mpr (Or.inl hp)) fun u hu ↦ ?_,
    fun p hp ↦ (hmemU p).mpr (Or.inl hp), fun p hp ↦ (hmemU p).mpr (Or.inr hp)⟩
  exact ((hmemU u).mp hu).elim (fun h ↦ ⟨hA.2.2.2.1 u h, hA.bounds h⟩)
    fun h ↦ ⟨hB.2.2.2.1 u h, hB.bounds h⟩
/-- Candidate enumeration indices $i \le t$ with $0 \le q_i \le r$. -/
def stageIdxCandidates (q : ℕ → ℚ) (r : ℚ) (t : ℕ) : List ℕ :=
  (List.range (t + 1)).filter fun i ↦ decide (0 ≤ q i) && decide (q i ≤ r)
/-- Membership characterization for `stageIdxCandidates`. -/
@[simp, grind =] theorem mem_stageIdxCandidates_iff {q : ℕ → ℚ} {r : ℚ} {t i : ℕ} :
    i ∈ stageIdxCandidates q r t ↔ i ≤ t ∧ 0 ≤ q i ∧ q i ≤ r := by simp [stageIdxCandidates]
open Computable in
private lemma computable_stageIdxCandidates {q : ℕ → ℚ} (hq : Computable q) :
    Computable₂ (stageIdxCandidates q) := by
  let op : ℚ × ℕ → List ℕ → List ℕ := fun p acc ↦
    _root_.cond (decide (0 ≤ q p.2) && decide (q p.2 ≤ p.1)) (p.2 :: acc) acc
  have hop : Computable₂ op := Computable₂.mk <| cond
    (Primrec.and.to_comp.comp
      (computable_ratLe_bool.comp (const 0) (hq.comp (snd.comp fst)))
      (computable_ratLe_bool.comp (hq.comp (snd.comp fst)) (fst.comp fst)))
    (list_cons.comp (snd.comp fst) snd) snd
  refine Computable₂.mk <| ((list_foldr hop []).comp
    (list_map (Primrec.list_range.to_comp.comp (succ.comp snd))
      ((fst.comp fst).pair snd).to₂)).of_eq fun ⟨r, t⟩ ↦ ?_
  dsimp only [stageIdxCandidates]; induction List.range (t + 1) with
  | nil => rfl
  | cons i _ ih =>
    rw [List.map_cons, List.foldr_cons, List.filter_cons, ih]; dsimp only [op]
    cases decide (0 ≤ q i) && decide (q i ≤ r) <;> rfl
/-- The sorted list of all enumerated values $q_i \in [0, r]$ up to stage $t$. -/
def stageChainCandidates (q : ℕ → ℚ) (r : ℚ) (t : ℕ) : List ℚ :=
  ((stageIdxCandidates q r t).map q).insertionSort (· ≤ ·)
/-- Definitional equality for `stageChainCandidates`. -/
theorem stageChainCandidates_def (q : ℕ → ℚ) (r : ℚ) (t : ℕ) :
    stageChainCandidates q r t = ((stageIdxCandidates q r t).map q).insertionSort (· ≤ ·) := rfl
/-- Membership characterization for `stageChainCandidates`. -/
@[simp, grind =] theorem mem_stageChainCandidates_iff {q : ℕ → ℚ} {r : ℚ} {t : ℕ} {p : ℚ} :
    p ∈ stageChainCandidates q r t ↔ ∃ i ≤ t, q i = p ∧ 0 ≤ p ∧ p ≤ r := by
  simp only [stageChainCandidates, List.mem_insertionSort, List.mem_map,
    mem_stageIdxCandidates_iff]
  exact ⟨fun ⟨i, ⟨hi, h0, hr⟩, hqi⟩ ↦ ⟨i, hi, hqi, hqi ▸ h0, hqi ▸ hr⟩,
    fun ⟨i, hi, hqi, h0, hr⟩ ↦ ⟨i, ⟨hi, hqi.symm ▸ h0, hqi.symm ▸ hr⟩, hqi⟩⟩
/-- When $q$ is injective, `stageChainCandidates q r t` has no duplicates. -/
theorem nodup_stageChainCandidates {q : ℕ → ℚ} (hq_inj : Function.Injective q) (r : ℚ) (t : ℕ) :
    (stageChainCandidates q r t).Nodup :=
  ((List.nodup_range.filter _).map hq_inj).perm (List.perm_insertionSort _ _).symm
/-- When $q$ is injective, `stageChainCandidates q r t` is strictly increasing. -/
theorem pairwise_lt_stageChainCandidates {q : ℕ → ℚ} (hq_inj : Function.Injective q)
    (r : ℚ) (t : ℕ) : (stageChainCandidates q r t).Pairwise (· < ·) :=
  ((List.pairwise_insertionSort (· ≤ ·) _).and
    (nodup_stageChainCandidates hq_inj r t)).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
/-- `stageChainCandidates q` is computable in $(r, t)$ whenever $q$ is computable. -/
theorem computable_stageChainCandidates {q : ℕ → ℚ} (hq : Computable q) :
    Computable₂ (stageChainCandidates q) :=
  Computable₂.mk <| computable_insertionSortRat.comp
    (Computable.list_map (computable_stageIdxCandidates hq) (hq.comp Computable.snd).to₂)
/-- Subset maximality: every valid chain at stage $t$ lies in `stageChainCandidates q r t`. -/
theorem IsValidChainAtStage.subset_stageChainCandidates {q : ℕ → ℚ} {r : ℚ} {n t : ℕ}
    {P : List ℚ} (hP : IsValidChainAtStage q r n t P) :
    ∀ p ∈ P, p ∈ stageChainCandidates q r t := fun p hp ↦
  let ⟨i, hi, hqi⟩ := hP.2.2.2.1 p hp
  mem_stageChainCandidates_iff.mpr ⟨i, hi, hqi, (hP.bounds hp).1, (hP.bounds hp).2⟩
/-- For injective $q$, a valid chain exists at stage $t$ iff `stageChainCandidates` is valid. -/
theorem isValidChainAtStage_iff_stageChainCandidates {q : ℕ → ℚ}
    (hq_inj : Function.Injective q) {r : ℚ} {n t : ℕ} :
    (∃ P : List ℚ, IsValidChainAtStage q r n t P) ↔
      IsValidChainAtStage q r n t (stageChainCandidates q r t) := by
  refine ⟨fun ⟨P, hP⟩ ↦ isValidChainAtStage_of_truncated_superset hP
    (hP.bounds (List.mem_of_mem_head? hP.2.1)).2 le_rfl
    (pairwise_lt_stageChainCandidates hq_inj r t)
    (fun p hp _ ↦ hP.subset_stageChainCandidates p hp) fun u hu ↦ ?_,
    fun h ↦ ⟨stageChainCandidates q r t, h⟩⟩
  obtain ⟨i, hi, hqi, h0, hr⟩ := mem_stageChainCandidates_iff.mp hu; exact ⟨⟨i, hi, hqi⟩, h0, hr⟩
/-- Boolean check that a rational list is strictly increasing with adjacent steps `< δ`. -/
def validChainStepsBool (δ : ℚ) : List ℚ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => decide (a < b) && decide (b - a < δ) && validChainStepsBool δ (b :: tl)
private lemma validChainStepsBool_eq_true_iff {δ : ℚ} {P : List ℚ} :
    validChainStepsBool δ P = true ↔
      P.Pairwise (· < ·) ∧ ∀ (j : ℕ) (hj : j + 1 < P.length), P[j + 1] - P[j] < δ := by
  rw [pairwise_lt_iff_adj]; induction P with
  | nil => simp [validChainStepsBool]
  | cons a tl ih => cases tl with
    | nil => simp [validChainStepsBool]
    | cons b tl' =>
      simp only [validChainStepsBool, Bool.and_eq_true, decide_eq_true_eq, ih]
      refine ⟨fun ⟨⟨hab, hdiff0⟩, hadj, hgap⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
        fun ⟨hadj, hgap⟩ ↦ ⟨⟨hadj 0 (by simp), hgap 0 (by simp)⟩,
          fun k hk ↦ hadj (k + 1) (Nat.succ_lt_succ hk),
          fun k hk ↦ hgap (k + 1) (Nat.succ_lt_succ hk)⟩⟩
      · cases j with | zero => exact hab | succ k => exact hadj k (Nat.lt_of_succ_lt_succ hj)
      · cases j with | zero => exact hdiff0 | succ k => exact hgap k (Nat.lt_of_succ_lt_succ hj)
open Computable in
private lemma computable_validChainStepsBool : Computable₂ validChainStepsBool := by
  let op : ℚ × ℚ → Option ℚ × Bool → Option ℚ × Bool := fun da s ↦
    (some da.2, Option.casesOn s.1 true fun b ↦
      (decide (da.2 < b) && decide (b - da.2 < da.1)) && s.2)
  have hop : Computable₂ op := Computable₂.mk <| (option_some.comp (snd.comp fst)).pair
    (option_casesOn (fst.comp snd) (const true) (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp (computable_ratLt_bool.comp (snd.comp (fst.comp fst)) snd)
        (computable_ratLt_bool.comp (computable_rat_sub.comp snd (snd.comp (fst.comp fst)))
          (fst.comp (fst.comp fst)))) (snd.comp (snd.comp fst))).to₂)
  refine Computable₂.mk <| (snd.comp ((list_foldr hop (none, true)).comp
    (list_map snd ((fst.comp fst).pair snd).to₂))).of_eq fun ⟨δ, P⟩ ↦ ?_
  suffices (P.map fun a ↦ (δ, a)).foldr op (none, true) = (P.head?, validChainStepsBool δ P) by
    dsimp only; rw [this]
  induction P with
  | nil => rfl
  | cons a tl ih => rw [List.map_cons, List.foldr_cons, ih]; cases tl <;> rfl
/-- Decidable stage test deciding whether `stageChainCandidates q r t` is valid. -/
def validChainBool (q : ℕ → ℚ) (r : ℚ) (n t : ℕ) : Bool :=
  let P := stageChainCandidates q r t
  Option.casesOn P.head? false (fun h ↦ decide (h = 0)) &&
    validChainStepsBool ((2 : ℚ) ^ (-(n : ℤ))) P &&
    Option.casesOn P.getLast? false
      (fun p ↦ decide (0 ≤ r - p) && decide (r - p < (2 : ℚ) ^ (-(n : ℤ))))
/-- `validChainBool q r n t = true` holds iff `stageChainCandidates q r t` is valid. -/
theorem validChainBool_eq_true_iff {q : ℕ → ℚ} {r : ℚ} {n t : ℕ} :
    validChainBool q r n t = true ↔ IsValidChainAtStage q r n t (stageChainCandidates q r t) := by
  dsimp only [validChainBool]; cases hP : stageChainCandidates q r t with
  | nil => simp [IsValidChainAtStage]
  | cons a tl =>
    have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
    rw [IsValidChainAtStage, List.getLast?_eq_some_getLast hne]
    simp only [List.head?_cons, Bool.and_eq_true, decide_eq_true_eq,
      validChainStepsBool_eq_true_iff, Option.some.injEq, Option.mem_def]
    refine ⟨fun ⟨⟨ha0, hpair, hgap⟩, hlo, hhi⟩ ↦ ⟨hne, ha0, hpair, fun p hp ↦ ?_, hgap, ?_⟩,
      fun ⟨_, ha0, hpair, _, hgap, hlast⟩ ↦ ⟨⟨ha0, hpair, hgap⟩, hlast _ rfl⟩⟩
    · obtain ⟨i, hi, hqi, _, _⟩ := mem_stageChainCandidates_iff.mp (hP ▸ hp); exact ⟨i, hi, hqi⟩
    · rintro p rfl; exact ⟨hlo, hhi⟩
open Computable in
/-- `validChainBool q` is computable in $((r, n), t)$ whenever $q$ is computable. -/
theorem computable_validChainBool {q : ℕ → ℚ} (hq : Computable q) :
    Computable fun p : (ℚ × ℕ) × ℕ ↦ validChainBool q p.1.1 p.1.2 p.2 := by
  have hP : Computable fun p : (ℚ × ℕ) × ℕ ↦ stageChainCandidates q p.1.1 p.2 :=
    (computable_stageChainCandidates hq).comp (fst.comp fst) snd
  have hpow : Computable fun p : (ℚ × ℕ) × ℕ ↦ (2 : ℚ) ^ (-(p.1.2 : ℤ)) :=
    computable_rat_pow2_neg_nat.comp (snd.comp fst)
  have hhead := option_casesOn (σ := Bool) (Primrec.list_head?.to_comp.comp hP) (const false)
    (computable_ratEqBool_step2.comp snd (const (0 : ℚ))).to₂
  have hlastOpt : Computable fun p : (ℚ × ℕ) × ℕ ↦ (stageChainCandidates q p.1.1 p.2).getLast? :=
    (Primrec.list_head?.to_comp.comp (list_reverse.comp hP)).of_eq fun _ ↦ List.head?_reverse
  have hsub : Computable fun px : ((ℚ × ℕ) × ℕ) × ℚ ↦ px.1.1.1 - px.2 :=
    computable_rat_sub.comp (fst.comp (fst.comp fst)) snd
  have hlast := option_casesOn (σ := Bool) hlastOpt (const false)
    (Primrec.and.to_comp.comp (computable_ratLe_bool.comp (const (0 : ℚ)) hsub)
      (computable_ratLt_bool.comp hsub (hpow.comp fst))).to₂
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp hhead (computable_validChainStepsBool.comp hpow hP)) hlast
/-- Halting predicate for the stage search defining $P(r, n)$. -/
def chainSearchDom (q : ℕ → ℚ) (r : ℚ) (n : ℕ) : Prop := ∃ t : ℕ, validChainBool q r n t = true
/-- Unfolding equivalence for `chainSearchDom`. -/
@[simp, grind =] theorem chainSearchDom_iff {q : ℕ → ℚ} {r : ℚ} {n : ℕ} :
    chainSearchDom q r n ↔ ∃ t : ℕ, validChainBool q r n t = true := Iff.rfl
/-- Minimal enumeration stage $t_0$ at which `validChainBool q r n t` evaluates to `true`. -/
noncomputable def chainStopStage (q : ℕ → ℚ) (r : ℚ) (n : ℕ) (h : chainSearchDom q r n) : ℕ := by
  classical exact Nat.find h
/-- At `chainStopStage q r n h`, `stageChainCandidates` is a valid chain. -/
theorem isValidChainAtStage_chainStopStage {q : ℕ → ℚ} {r : ℚ} {n : ℕ}
    (h : chainSearchDom q r n) :
    IsValidChainAtStage q r n (chainStopStage q r n h)
      (stageChainCandidates q r (chainStopStage q r n h)) :=
  validChainBool_eq_true_iff.mp (by classical exact Nat.find_spec h)
/-- Minimality of `chainStopStage`. -/
theorem chainStopStage_le {q : ℕ → ℚ} {r : ℚ} {n : ℕ}
    (h : chainSearchDom q r n) {t : ℕ} (ht : validChainBool q r n t = true) :
    chainStopStage q r n h ≤ t := by classical exact Nat.find_min' h ht
private lemma chainStopStage_mem_rfind {q : ℕ → ℚ} {r : ℚ} {n : ℕ} (h : chainSearchDom q r n) :
    chainStopStage q r n h ∈ Nat.rfind (fun t : ℕ ↦ Part.some (validChainBool q r n t)) := by
  classical
  exact mem_rfind_bool_iff_step2.mpr
    ⟨Nat.find_spec h, fun m hm ↦ Bool.eq_false_iff.mpr (Nat.find_min h hm)⟩
/-- The partial computable chain tuple $P(r, n)$ at minimal halting stage. -/
noncomputable def chainP (q : ℕ → ℚ) (r : ℚ) (n : ℕ) : Part (List ℚ) :=
  (Nat.rfind fun t : ℕ ↦ Part.some (validChainBool q r n t)).map (stageChainCandidates q r)
/-- Definitional equality for `chainP`. -/
theorem chainP_def (q : ℕ → ℚ) (r : ℚ) (n : ℕ) : chainP q r n =
    (Nat.rfind fun t ↦ Part.some (validChainBool q r n t)).map (stageChainCandidates q r) := rfl
/-- `chainP q` is partially computable (`Partrec₂`) whenever $q$ is computable. -/
theorem partrec_chainP {q : ℕ → ℚ} (hq : Computable q) : Partrec₂ (chainP q) :=
  (Partrec.rfind (computable_validChainBool hq).partrec.to₂).map
    ((computable_stageChainCandidates hq).comp
      (Computable.fst.comp Computable.fst) Computable.snd).to₂
/-- Evaluation of `chainP` at `chainStopStage`. -/
theorem chainP_mem_of_chainSearchDom {q : ℕ → ℚ} {r : ℚ} {n : ℕ} (h : chainSearchDom q r n) :
    stageChainCandidates q r (chainStopStage q r n h) ∈ chainP q r n :=
  Part.mem_map _ (chainStopStage_mem_rfind h)
/-- Domain characterization for `chainP`. -/
@[simp, grind =] theorem chainP_dom_iff {q : ℕ → ℚ} {r : ℚ} {n : ℕ} :
    (chainP q r n).Dom ↔ chainSearchDom q r n := by
  refine ⟨fun hdom ↦ ?_, fun h ↦ (chainP_mem_of_chainSearchDom h).fst⟩
  obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom; rw [chainP, Part.mem_map_iff] at hmem
  obtain ⟨t, ht, _⟩ := hmem; exact ⟨t, (mem_rfind_bool_iff_step2.mp ht).1⟩
/-- Membership characterization for `chainP q r n`. -/
theorem mem_chainP_iff {q : ℕ → ℚ} {r : ℚ} {n : ℕ} {L : List ℚ} : L ∈ chainP q r n ↔
    ∃ h : chainSearchDom q r n, L = stageChainCandidates q r (chainStopStage q r n h) :=
  ⟨fun hL ↦ let h := chainP_dom_iff.mp hL.fst
    ⟨h, Part.mem_unique hL (chainP_mem_of_chainSearchDom h)⟩,
    fun ⟨h, hEq⟩ ↦ hEq ▸ chainP_mem_of_chainSearchDom h⟩
end StageChains

section Step2FunctionAndDomains
/-- Value $\min\{\tilde{g}(p) + 2^K (r - p) : p \in P\}$ on a chain list $P$. -/
noncomputable def step2FVal (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (P : List ℚ) : ℚ :=
  ratListMin (P.map fun p ↦ evalOrZero (gTildeOnQ g q p) + (2 : ℚ) ^ K * (r - p))
/-- Stage-indexed value $\min\{\tilde{g}(q_i) + 2^K (r - q_i) : i \le t,\; 0 \le q_i \le r\}$. -/
noncomputable def step2FStageVal (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (t : ℕ) : ℚ :=
  ratListMin ((stageIdxCandidates q r t).map fun i ↦ gTildeAtIdx g q i + (2 : ℚ) ^ K * (r - q i))
open Computable in
private lemma computable_step2FStageVal {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hg : Partrec g) (hq : IsSolovayDomEnum g q) (K : ℕ) : Computable₂ (step2FStageVal g q K) :=
  Computable₂.mk <| computable_ratListMin.comp (list_map
    (computable_stageIdxCandidates hq.computable)
    (Computable₂.mk <| computable_rat_add.comp ((computable_gTildeAtIdx hg hq).comp snd)
      (computable_rat_mul.comp (const ((2 : ℚ) ^ K))
        (computable_rat_sub.comp (fst.comp fst) (hq.computable.comp snd)))))
private lemma step2FStageVal_eq_step2FVal {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (K : ℕ) (r : ℚ) (t : ℕ) :
    step2FStageVal g q K r t = step2FVal g q K r (stageChainCandidates q r t) := by
  dsimp only [step2FStageVal, step2FVal]; refine ratListMin_eq_of_mem_iff fun y ↦ ?_
  simp only [List.mem_map, mem_stageIdxCandidates_iff, mem_stageChainCandidates_iff]
  exact ⟨fun ⟨i, ⟨hi, h0, hr⟩, hy⟩ ↦ ⟨q i, ⟨i, hi, rfl, h0, hr⟩,
      by rwa [evalOrZero_of_mem (gTildeOnQ_apply_eq hq i)]⟩,
    fun ⟨p, ⟨i, hi, hqi, h0, hr⟩, hy⟩ ↦ ⟨i, ⟨hi, hqi.symm ▸ h0, hqi.symm ▸ hr⟩,
      by subst hqi; rw [evalOrZero_of_mem (gTildeOnQ_apply_eq hq i)] at hy; exact hy⟩⟩
/-- Step-2 partial function $f(r, n) = \min\{\tilde{g}(p) + 2^K (r - p) : p \in P(r, n)\}$. -/
noncomputable def step2F (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (n : ℕ) : Part ℚ :=
  (Nat.rfind fun t : ℕ ↦ Part.some (validChainBool q r n t)).map (step2FStageVal g q K r)
/-- Definitional equality for `step2F`. -/
theorem step2F_def (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (n : ℕ) : step2F g q K r n =
    (Nat.rfind fun t : ℕ ↦ Part.some (validChainBool q r n t)).map (step2FStageVal g q K r) := rfl
/-- `step2F g q K` is partially computable (`Partrec₂`). -/
theorem partrec_step2F {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hg : Partrec g) (hq : IsSolovayDomEnum g q) (K : ℕ) : Partrec₂ (step2F g q K) :=
  (Partrec.rfind (computable_validChainBool hq.computable).partrec.to₂).map
    ((computable_step2FStageVal hg hq K).comp
      (Computable.fst.comp Computable.fst) Computable.snd).to₂
/-- `step2F` and `chainP` have the exact same domain. -/
@[simp, grind =] theorem step2F_dom_iff_chainP_dom {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ}
    {r : ℚ} {n : ℕ} : (step2F g q K r n).Dom ↔ (chainP q r n).Dom := by simp [step2F, chainP]
/-- Domain of `step2F` in terms of `chainSearchDom`. -/
theorem step2F_dom_iff {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ} :
    (step2F g q K r n).Dom ↔ chainSearchDom q r n :=
  step2F_dom_iff_chainP_dom.trans chainP_dom_iff
/-- Evaluation of `step2F` at `chainStopStage`. -/
theorem step2F_mem_of_chainSearchDom {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ}
    (h : chainSearchDom q r n) :
    step2FStageVal g q K r (chainStopStage q r n h) ∈ step2F g q K r n :=
  Part.mem_map _ (chainStopStage_mem_rfind h)
/-- `step2F` equals `(chainP q r n).map (step2FVal g q K r)`. -/
theorem step2F_eq_map_chainP {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (K : ℕ) (r : ℚ) (n : ℕ) :
    step2F g q K r n = (chainP q r n).map (step2FVal g q K r) := by
  dsimp only [step2F, chainP]; rw [Part.map_map]
  congr 1; funext t; exact step2FStageVal_eq_step2FVal hq K r t
/-- Upper bound on `step2F` from any candidate index $i \le t_0$ with $0 \le q_i \le r$. -/
theorem step2F_le_of_le_stopStage {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ}
    (h : chainSearchDom q r n) {v : ℚ} (hv : v ∈ step2F g q K r n)
    {i : ℕ} (hi : i ≤ chainStopStage q r n h) (hq0 : 0 ≤ q i) (hqr : q i ≤ r) :
    v ≤ gTildeAtIdx g q i + (2 : ℚ) ^ K * (r - q i) := by
  rw [Part.mem_unique hv (step2F_mem_of_chainSearchDom h)]; dsimp only [step2FStageVal]
  exact ratListMin_le_of_mem
    (List.mem_map.mpr ⟨i, mem_stageIdxCandidates_iff.mpr ⟨hi, hq0, hqr⟩, rfl⟩)
/-- Every value `v ∈ step2F g q K r n` is attained at some $i \le t_0$ with $0 \le q_i \le r$. -/
theorem exists_eq_of_mem_step2F {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ}
    {v : ℚ} (hv : v ∈ step2F g q K r n) :
    ∃ h : chainSearchDom q r n, ∃ i ≤ chainStopStage q r n h,
      0 ≤ q i ∧ q i ≤ r ∧ v = gTildeAtIdx g q i + (2 : ℚ) ^ K * (r - q i) := by
  have h : chainSearchDom q r n := step2F_dom_iff.mp hv.fst
  obtain ⟨i₀, hi₀, hqi₀, h0₀, hr₀⟩ := mem_stageChainCandidates_iff.mp
    (List.mem_of_mem_head? (isValidChainAtStage_chainStopStage h).2.1)
  have hne_map : ((stageIdxCandidates q r (chainStopStage q r n h)).map fun i ↦
      gTildeAtIdx g q i + (2 : ℚ) ^ K * (r - q i)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_map.mpr
      ⟨i₀, mem_stageIdxCandidates_iff.mpr ⟨hi₀, hqi₀ ▸ h0₀, hqi₀ ▸ hr₀⟩, rfl⟩)
  obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_ratListMin_eq hne_map
  obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hy_mem
  obtain ⟨hi_le, hq0, hqr⟩ := mem_stageIdxCandidates_iff.mp hi_mem
  exact ⟨h, i, hi_le, hq0, hqr, (Part.mem_unique hv (step2F_mem_of_chainSearchDom h)).trans hy_eq⟩
/-- Precision-expanded domain $D_\beta = \{(r, n) \mid 0 \le r < \beta + 2^{-n}\}$. -/
def domainDBeta (β : ℝ) : Set (ℚ × ℕ) :=
  {rn : ℚ × ℕ | 0 ≤ rn.1 ∧ (rn.1 : ℝ) < β + (2 : ℝ) ^ (-(rn.2 : ℤ))}
/-- Definitional equality for `domainDBeta`. -/
theorem domainDBeta_def (β : ℝ) :
    domainDBeta β = {rn : ℚ × ℕ | 0 ≤ rn.1 ∧ (rn.1 : ℝ) < β + (2 : ℝ) ^ (-(rn.2 : ℤ))} := rfl
/-- Membership characterization for `domainDBeta`. -/
@[simp, grind =] theorem mem_domainDBeta_iff {β : ℝ} {rn : ℚ × ℕ} :
    rn ∈ domainDBeta β ↔ 0 ≤ rn.1 ∧ (rn.1 : ℝ) < β + (2 : ℝ) ^ (-(rn.2 : ℤ)) := Iff.rfl
/-- Precision-expanded maximal domain $D_b = D_{\mathrm{maxDomThreshold}(g)}$. -/
noncomputable def domainDb (g : ℚ →. ℚ) : Set (ℚ × ℕ) := domainDBeta (maxDomThreshold g)
/-- Definitional equality for `domainDb`. -/
theorem domainDb_def (g : ℚ →. ℚ) : domainDb g = domainDBeta (maxDomThreshold g) := rfl
/-- Membership characterization for `domainDb`. -/
@[simp, grind =] theorem mem_domainDb_iff {g : ℚ →. ℚ} {rn : ℚ × ℕ} : rn ∈ domainDb g ↔
    0 ≤ rn.1 ∧ (rn.1 : ℝ) < maxDomThreshold g + (2 : ℝ) ^ (-(rn.2 : ℤ)) := Iff.rfl
/-- Inclusion $D_\beta \subseteq D_b$ for any $\mathbb{Q}$-translation function $g$ from $\beta$
to $\alpha$. -/
theorem domainDBeta_subset_domainDb {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) : domainDBeta β ⊆ domainDb g :=
  fun _ hrn ↦ ⟨hrn.1, by linarith [hrn.2, le_maxDomThreshold_of_isQTranslationFun hg]⟩
end Step2FunctionAndDomains

section Claim2
private lemma exists_stage_bound_of_forall_dom {q : ℕ → ℚ}
    (P : List ℚ) (hdom : ∀ p ∈ P, ∃ i : ℕ, q i = p) : ∃ t : ℕ, ∀ p ∈ P, ∃ i ≤ t, q i = p := by
  induction P with
  | nil => exact ⟨0, fun _ hp ↦ by simp at hp⟩
  | cons a tl ih =>
    obtain ⟨ia, hia⟩ := hdom a List.mem_cons_self
    obtain ⟨t₀, ht₀⟩ := ih fun p hp ↦ hdom p (List.mem_cons_of_mem a hp)
    refine ⟨Max.max ia t₀, fun p hp ↦ (List.mem_cons.mp hp).elim
      (fun h ↦ ⟨ia, le_max_left _ _, h ▸ hia⟩) fun htl ↦ ?_⟩
    obtain ⟨i, hi, hqi⟩ := ht₀ p htl; exact ⟨i, hi.trans (le_max_right _ _), hqi⟩
/-- Both $P(r, n)$ and $f(r, n)$ halt for every $(r, n) \in D_b$. -/
theorem step2F_dom_of_mem_domainDb {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {r : ℚ} {n : ℕ} (hrn : (r, n) ∈ domainDb g) :
    (chainP q r n).Dom ∧ (step2F g q K r n).Dom := by
  suffices hdom : chainSearchDom q r n from ⟨chainP_dom_iff.mpr hdom, step2F_dom_iff.mpr hdom⟩
  obtain ⟨hr0, hr_lt⟩ := mem_domainDb_iff.mp hrn
  have hb_pos : 0 < maxDomThreshold g := hβ.trans_le (le_maxDomThreshold_of_isQTranslationFun hg)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨0, validChainBool_eq_true_iff.mpr
      ((isValidChainAtStage_iff_stageChainCandidates hq.injective).mp ⟨[0], ?_⟩)⟩
    refine ⟨List.cons_ne_nil _ _, rfl, List.pairwise_singleton _ _, fun p hp ↦ ?_,
      fun j hj ↦ by simp at hj, fun p hp ↦ ?_⟩
    · rcases List.mem_singleton.mp hp with rfl; exact ⟨0, le_rfl, hq.zero⟩
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hp; subst hp
      simp only [sub_self]; exact ⟨le_rfl, by positivity⟩
  · have hlt_min : Max.max 0 ((r : ℝ) - (2 : ℝ) ^ (-(n : ℤ))) <
        Min.min (r : ℝ) (maxDomThreshold g) := max_lt (lt_min (Rat.cast_pos.mpr hr_pos) hb_pos)
      (lt_min (sub_lt_self _ (by positivity)) (by linarith))
    obtain ⟨rTop, hrTop_lo, hrTop_hi⟩ := exists_rat_btwn hlt_min
    have hrTop_pos : (0 : ℚ) < rTop := Rat.cast_pos.mp ((le_max_left _ _).trans_lt hrTop_lo)
    have hrTop_lt_r : rTop < r := Rat.cast_lt.mp (hrTop_hi.trans_le (min_le_left _ _))
    have hrTop_lt_b : (rTop : ℝ) < maxDomThreshold g := hrTop_hi.trans_le (min_le_right _ _)
    have hr_sub_lt : r - rTop < (2 : ℚ) ^ (-(n : ℤ)) := by
      rw [← Rat.cast_lt (K := ℝ)]; push_cast
      linarith [le_max_right 0 ((r : ℝ) - (2 : ℝ) ^ (-(n : ℤ)))]
    obtain ⟨k, hk⟩ := exists_nat_gt (rTop / (2 : ℚ) ^ (-(n : ℤ)))
    let M : ℕ := k + 1
    have hM_pos : (0 : ℚ) < (M : ℚ) := by positivity
    have hstep_pos : (0 : ℚ) < rTop / (M : ℚ) := div_pos hrTop_pos hM_pos
    have hstep_lt : rTop / (M : ℚ) < (2 : ℚ) ^ (-(n : ℤ)) := by
      rw [div_lt_iff₀ hM_pos]
      have hk' := (div_lt_iff₀ (show (0 : ℚ) < (2 : ℚ) ^ (-(n : ℤ)) by positivity)).mp hk
      nlinarith [show (k : ℚ) < (M : ℚ) by exact_mod_cast Nat.lt_succ_self k]
    let P : List ℚ := (List.range (M + 1)).map fun (j : ℕ) ↦ (j : ℚ) * (rTop / (M : ℚ))
    have hP_dom : ∀ p ∈ P, ∃ i : ℕ, q i = p := fun p hp ↦ by
      obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hp
      have hj_le : j ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp hj_mem)
      have hp_le_top : (j : ℚ) * (rTop / (M : ℚ)) ≤ rTop :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) hstep_pos.le).trans_eq
          (mul_div_cancel₀ rTop hM_pos.ne')
      exact (hq.dom_iff _).mp (dom_of_lt_maxDomThreshold hg (by positivity)
        ((Rat.cast_le.mpr hp_le_top).trans_lt hrTop_lt_b))
    obtain ⟨t, ht⟩ := exists_stage_bound_of_forall_dom P hP_dom
    refine ⟨t, validChainBool_eq_true_iff.mpr
      ((isValidChainAtStage_iff_stageChainCandidates hq.injective).mp ⟨P, ?_⟩)⟩
    have hP_len : P.length = M + 1 := by simp [P]
    have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨hP_ne, by rw [List.head?_eq_some_head hP_ne, List.head_eq_getElem]; simp [P], ?_,
      ht, ?_, ?_⟩
    · rw [pairwise_lt_iff_adj]; intro j hj; rw [hP_len] at hj
      simp only [P, List.getElem_map, List.getElem_range]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hstep_pos
    · intro j hj; rw [hP_len] at hj; simp only [P, List.getElem_map, List.getElem_range]
      rwa [show ((j + 1 : ℕ) : ℚ) * (rTop / (M : ℚ)) - (j : ℚ) * (rTop / (M : ℚ)) =
        rTop / (M : ℚ) by push_cast; ring]
    · intro p hp
      rw [Option.mem_def, List.getLast?_eq_some_getLast hP_ne, Option.some.injEq] at hp; subst hp
      rw [List.getLast_eq_getElem]; simp only [P, hP_len, Nat.add_sub_cancel, List.getElem_map,
        List.getElem_range, mul_div_cancel₀ rTop hM_pos.ne']
      exact ⟨by linarith, hr_sub_lt⟩
/-- Both $P(r, n)$ and $f(r, n)$ halt for every $r \in \mathbb{Q} \cap [0, b)$ and $n \in
\mathbb{N}$. -/
theorem step2F_dom_of_lt_maxDomThreshold {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hrb : (r : ℝ) < maxDomThreshold g) (n : ℕ) :
    (chainP q r n).Dom ∧ (step2F g q K r n).Dom :=
  step2F_dom_of_mem_domainDb hβ hg hq K ⟨hr0, hrb.trans (lt_add_of_pos_right _ (by positivity))⟩
/-- Upper bound $f(r, n) < \alpha + 2^{-(n - K - 1)}$ for every $(r, n) \in D_\beta$. -/
theorem step2F_lt_alpha_add_of_mem_domainDBeta {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {r : ℚ} {n : ℕ} (hrn : (r, n) ∈ domainDBeta β) :
    (step2F g q K r n).Dom ∧
      ∀ v ∈ step2F g q K r n, (v : ℝ) < α + (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) := by
  refine ⟨(step2F_dom_of_mem_domainDb hβ hg hq K (domainDBeta_subset_domainDb hg hrn)).2,
    fun v hv ↦ ?_⟩
  have hdom : chainSearchDom q r n := step2F_dom_iff.mp hv.fst
  let P := stageChainCandidates q r (chainStopStage q r n hdom)
  have hP : IsValidChainAtStage q r n (chainStopStage q r n hdom) P :=
    isValidChainAtStage_chainStopStage hdom
  have hne : P ≠ [] := hP.1
  obtain ⟨_, hr_lt⟩ := mem_domainDBeta_iff.mp hrn
  obtain ⟨p, hpP, hp_cut, hp_dist⟩ : ∃ p ∈ P,
      p ∈ leftCut β ∧ (r : ℝ) - (p : ℝ) < 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
    rcases lt_or_ge ((P.getLast hne : ℚ) : ℝ) β with hlast_lt | hlast_ge
    · have hm := Option.mem_def.mpr (List.getLast?_eq_some_getLast hne)
      have hc := Rat.cast_lt (K := ℝ).mpr (hP.2.2.2.2.2 _ hm).2; push_cast at hc
      exact ⟨_, List.getLast_mem hne, ⟨(hP.bounds (List.getLast_mem hne)).1, hlast_lt⟩,
        by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) by positivity]⟩
    · have h0 : ¬ β ≤ (P[0]'(List.length_pos_of_ne_nil hne) : ℝ) :=
        not_le_of_gt (by simpa [getElem_zero_eq_of_head? hne hP.2.1] using hβ)
      obtain ⟨m, hm, hm_lt, _⟩ :=
        exists_adj_of_not_first_last hne (fun p ↦ β ≤ (p : ℝ)) h0 hlast_ge
      have hc := Rat.cast_lt (K := ℝ).mpr (hP.2.2.2.2.1 m hm); push_cast at hc
      exact ⟨_, List.getElem_mem _, ⟨(hP.bounds (List.getElem_mem _)).1, lt_of_not_ge hm_lt⟩,
        by linarith⟩
  obtain ⟨i, hi_le, hqi, h0i, hri⟩ := mem_stageChainCandidates_iff.mp hpP
  have hgt_lt := gTildeAtIdx_lt_alpha_of_leftCut hg hq (hqi.symm ▸ hp_cut)
  have hc := Rat.cast_le (K := ℝ).mpr
    (step2F_le_of_le_stopStage hdom hv hi_le (hqi ▸ h0i) (hqi ▸ hri))
  rw [hqi] at hc; push_cast at hc
  have hpow_eq : (2 : ℝ) ^ K * (2 * (2 : ℝ) ^ (-(n : ℤ))) =
      (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) := by
    rw [← zpow_natCast (2 : ℝ) K, show (2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
        (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(n : ℤ)) by rw [zpow_one],
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
  linarith [hpow_eq ▸ mul_lt_mul_of_pos_left hp_dist (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
/-- Monotonicity of `chainStopStage` and $P(r_1, n) \subseteq P(r_2, n)$ for $0 \le r_1 \le r_2$.
-/
theorem chainP_subset_of_le {q : ℕ → ℚ} (hq_inj : Function.Injective q)
    {r₁ r₂ : ℚ} {n : ℕ} (hdom₂ : chainSearchDom q r₂ n) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    ∃ hdom₁ : chainSearchDom q r₁ n,
      chainStopStage q r₁ n hdom₁ ≤ chainStopStage q r₂ n hdom₂ ∧
      ∀ L₁ ∈ chainP q r₁ n, ∀ L₂ ∈ chainP q r₂ n, ∀ x ∈ L₁, x ∈ L₂ := by
  let t₂ := chainStopStage q r₂ n hdom₂
  have hvalid₁ : IsValidChainAtStage q r₁ n t₂ (stageChainCandidates q r₁ t₂) :=
    isValidChainAtStage_of_truncated_superset (isValidChainAtStage_chainStopStage hdom₂)
      hr₁ hle (pairwise_lt_stageChainCandidates hq_inj r₁ t₂)
      (fun p hp hp₁ ↦ let ⟨i, hi, hqi, h0, _⟩ := mem_stageChainCandidates_iff.mp hp
        mem_stageChainCandidates_iff.mpr ⟨i, hi, hqi, h0, hp₁⟩)
      fun u hu ↦ let ⟨i, hi, hqi, h0, hu₁⟩ := mem_stageChainCandidates_iff.mp hu
        ⟨⟨i, hi, hqi⟩, h0, hu₁⟩
  have hdom₁ : chainSearchDom q r₁ n := ⟨t₂, validChainBool_eq_true_iff.mpr hvalid₁⟩
  have ht_le := chainStopStage_le hdom₁ (validChainBool_eq_true_iff.mpr hvalid₁)
  refine ⟨hdom₁, ht_le, fun L₁ hL₁ L₂ hL₂ x hx ↦ ?_⟩
  rw [Part.mem_unique hL₁ (chainP_mem_of_chainSearchDom hdom₁)] at hx
  rw [Part.mem_unique hL₂ (chainP_mem_of_chainSearchDom hdom₂)]
  obtain ⟨i, hi, hqi, h0, hx1⟩ := mem_stageChainCandidates_iff.mp hx
  exact mem_stageChainCandidates_iff.mpr ⟨i, hi.trans ht_le, hqi, h0, hx1.trans hle⟩
/-- Chain inclusion $P(r_1, n)\downarrow \subseteq P(r_2, n)$ for $0 \le r_1 < r_2$. -/
theorem chainP_subset_of_lt {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ}
    (hdom₂ : (step2F g q K r₂ n).Dom) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    (chainP q r₁ n).Dom ∧ ∀ L₁ ∈ chainP q r₁ n, ∀ L₂ ∈ chainP q r₂ n, ∀ x ∈ L₁, x ∈ L₂ := by
  obtain ⟨hdom₁, _, hsub⟩ := chainP_subset_of_le hq.injective (step2F_dom_iff.mp hdom₂) hr₁ hlt.le
  exact ⟨chainP_dom_iff.mpr hdom₁, hsub⟩
/-- Second-argument bound: for $m < n$ and $(r, n) \in \mathrm{dom}(f)$, $P(r, m) \subseteq
P(r, n)$ and $0 \le f(r, m) - f(r, n) < 2^{-(m - K)}$. -/
theorem step2F_second_arg_lipschitz {g : ℚ →. ℚ} {q : ℕ → ℚ}
    {K : ℕ} {r : ℚ} {m n : ℕ}
    (hdom_n : (step2F g q K r n).Dom) (hmn : m < n) :
    (chainP q r m).Dom ∧ (step2F g q K r m).Dom ∧
      (∀ Lm ∈ chainP q r m, ∀ Ln ∈ chainP q r n, ∀ x ∈ Lm, x ∈ Ln) ∧
      ∀ vm ∈ step2F g q K r m, ∀ vn ∈ step2F g q K r n,
        0 ≤ vm - vn ∧ ((vm : ℝ) - (vn : ℝ)) < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) := by
  have hcs_n : chainSearchDom q r n := step2F_dom_iff.mp hdom_n
  let t_n := chainStopStage q r n hcs_n
  have hpow_le : (2 : ℚ) ^ (-(n : ℤ)) ≤ (2 : ℚ) ^ (-(m : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hvalid_m : IsValidChainAtStage q r m t_n (stageChainCandidates q r t_n) := by
    obtain ⟨hne, hhd, hpair, hidx, hgap, hlast⟩ := isValidChainAtStage_chainStopStage hcs_n
    exact ⟨hne, hhd, hpair, hidx, fun j hj ↦ (hgap j hj).trans_le hpow_le,
      fun p hp ↦ ⟨(hlast p hp).1, (hlast p hp).2.trans_le hpow_le⟩⟩
  have hcs_m : chainSearchDom q r m := ⟨t_n, validChainBool_eq_true_iff.mpr hvalid_m⟩
  let t_m := chainStopStage q r m hcs_m
  have htm_le : t_m ≤ t_n := chainStopStage_le hcs_m (validChainBool_eq_true_iff.mpr hvalid_m)
  refine ⟨chainP_dom_iff.mpr hcs_m, step2F_dom_iff.mpr hcs_m, fun Lm hLm Ln hLn x hx ↦ ?_,
    fun vm hvm vn hvn ↦ ?_⟩
  · rw [Part.mem_unique hLm (chainP_mem_of_chainSearchDom hcs_m)] at hx
    rw [Part.mem_unique hLn (chainP_mem_of_chainSearchDom hcs_n)]
    obtain ⟨i, hi, hqi, h0, hxr⟩ := mem_stageChainCandidates_iff.mp hx
    exact mem_stageChainCandidates_iff.mpr ⟨i, hi.trans htm_le, hqi, h0, hxr⟩
  · obtain ⟨_, j₀, hj₀_le, hqj₀_0, hqj₀_r, hvm_eq⟩ := exists_eq_of_mem_step2F hvm
    refine ⟨sub_nonneg.mpr (hvm_eq ▸ step2F_le_of_le_stopStage hcs_n hvn (hj₀_le.trans htm_le)
      hqj₀_0 hqj₀_r), ?_⟩
    obtain ⟨_, i, _, hqi_0, hqi_r, hvn_eq⟩ := exists_eq_of_mem_step2F hvn
    have hrat : vm - vn < (2 : ℚ) ^ (-((m : ℤ) - (K : ℤ))) := by
      rcases le_or_gt i t_m with hi_tm | htm_lt_i
      · have hle := hvn_eq ▸ step2F_le_of_le_stopStage hcs_m hvm hi_tm hqi_0 hqi_r
        linarith [show (0 : ℚ) < (2 : ℚ) ^ (-((m : ℤ) - (K : ℤ))) by positivity]
      · obtain ⟨p', hp'_mem, hp'_le, hp'_gap⟩ :=
          (isValidChainAtStage_chainStopStage hcs_m).exists_le_sub_lt hqi_0 hqi_r
        obtain ⟨j, hj_le, hqj, h0j, hrj⟩ := mem_stageChainCandidates_iff.mp hp'_mem
        have hgt_mono := (gTildeAtIdx_halfMono (g := g) (by omega : j ≤ i) (hqj ▸ hp'_le)).2
        have hvm_le := step2F_le_of_le_stopStage hcs_m hvm hj_le (hqj ▸ h0j) (hqj ▸ hrj)
        have hpow_id : (2 : ℚ) ^ K * (2 : ℚ) ^ (-(m : ℤ)) =
            (2 : ℚ) ^ (-((m : ℤ) - (K : ℤ))) := by
          rw [← zpow_natCast (2 : ℚ) K, ← zpow_add₀ (by norm_num)]; congr 1; omega
        linarith [hpow_id ▸ hqj ▸
          mul_lt_mul_of_pos_left hp'_gap (show (0 : ℚ) < (2 : ℚ) ^ K by positivity)]
    have hc := Rat.cast_lt (K := ℝ).mpr hrat; push_cast at hc; exact hc
/-- First-argument Lipschitz bound $f(r_2, n) - f(r_1, n) \le 2^K (r_2 - r_1)$ for
$0 \le r_1 \le r_2$. -/
theorem step2F_first_arg_lipschitz_of_le {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ}
    (hdom₂ : (step2F g q K r₂ n).Dom) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    (step2F g q K r₁ n).Dom ∧
      ∀ v₁ ∈ step2F g q K r₁ n, ∀ v₂ ∈ step2F g q K r₂ n, v₂ - v₁ ≤ (2 : ℚ) ^ K * (r₂ - r₁) := by
  have hcs₂ : chainSearchDom q r₂ n := step2F_dom_iff.mp hdom₂
  obtain ⟨hcs₁, ht_le, _⟩ := chainP_subset_of_le hq.injective hcs₂ hr₁ hle
  refine ⟨step2F_dom_iff.mpr hcs₁, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  obtain ⟨_, i, hi_le, hqi_0, hqi_r₁, hv₁_eq⟩ := exists_eq_of_mem_step2F hv₁
  linarith [step2F_le_of_le_stopStage hcs₂ hv₂ (hi_le.trans ht_le) hqi_0 (hqi_r₁.trans hle)]
/-- Sharp non-strict first-argument Lipschitz bound $f(r_2, n) - f(r_1, n)\downarrow \le
2^K (r_2 - r_1)$ for $0 \le r_1 < r_2$. -/
theorem step2F_first_arg_lipschitz {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ}
    (hdom₂ : (step2F g q K r₂ n).Dom) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    (step2F g q K r₁ n).Dom ∧
      ∀ v₁ ∈ step2F g q K r₁ n, ∀ v₂ ∈ step2F g q K r₂ n, v₂ - v₁ ≤ (2 : ℚ) ^ K * (r₂ - r₁) :=
  step2F_first_arg_lipschitz_of_le hq hdom₂ hr₁ hlt.le
/-- Rescaled Solovay reduction $1/2 \le_{\mathrm{S}} \beta$ to a non-left-c.e. real
$\beta \in (0, 1/2)$ whose $\mathbb{Q}$-translation function $g$ has domain inside
$\mathbb{Q} \cap [0, 1/2)$. -/
theorem exists_nonleftce_solovay_on_half :
    ∃ (g : ℚ →. ℚ) (β c : ℝ),
      0 < β ∧ β < 1 / 2 ∧ ¬ IsLeftComputableReal β ∧
      IsQTranslationFun g β (1 / 2) ∧
      (∀ p ∈ leftCut β, ∀ s ∈ g p, 1 / 2 - (s : ℝ) < c * (β - (p : ℝ))) ∧
      (∀ p r, r ∈ g p → p < 1 / 2) := by
  obtain ⟨β₀, ⟨hβ₀_pos, hβ₀_lt⟩, hβ₀_not_lce, ⟨g₀, hg₀, c₀, hc₀⟩⟩ :=
    one_solovay_reducible_to_nonleftce
  let β : ℝ := β₀ / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith
  have hβ_not_lce : ¬ IsLeftComputableReal β := fun hlβ ↦ hβ₀_not_lce <| by
    obtain ⟨a, ha_comp, ha_mono, ha_tend⟩ := isLeftComputableReal_iff.mp hlβ
    refine isLeftComputableReal_iff.mpr ⟨fun n ↦ 2 * a n,
      computable_rat_mul.comp (Computable.const 2) ha_comp,
      fun m n hmn ↦ by linarith [ha_mono hmn], ?_⟩
    have ht := ha_tend.const_mul (2 : ℝ)
    rw [show 2 * β = β₀ by dsimp [β]; ring] at ht
    exact ht.congr fun n ↦ by push_cast; rfl
  let g : ℚ →. ℚ := fun p ↦ if 0 ≤ p ∧ p < 1 / 2 then (g₀ (2 * p)).map (· / 2) else Part.none
  have hg_mem : ∀ {p r : ℚ}, r ∈ g p ↔ (0 ≤ p ∧ p < 1 / 2) ∧ ∃ s ∈ g₀ (2 * p), s / 2 = r := by
    intro p r; dsimp only [g]; by_cases h : 0 ≤ p ∧ p < 1 / 2
    · rw [ite_eq_left h, Part.mem_map_iff]; exact ⟨fun hr ↦ ⟨h, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
    · rw [ite_eq_right h]; constructor
      · intro hr; simp at hr
      · rintro ⟨hp, _⟩; exact False.elim (h hp)
  have hg_part : Partrec g := by
    let gate : ℚ → Option ℚ := fun p ↦
      bif decide (0 ≤ p) && decide (p < 1 / 2) then some (2 * p) else none
    have hgate : Computable gate := Computable.cond
      (Primrec.and.to_comp.comp
        (computable_ratLe_bool.comp (Computable.const 0) Computable.id)
        (computable_ratLt_bool.comp Computable.id (Computable.const (1 / 2))))
      (Computable.option_some.comp (computable_rat_mul.comp (Computable.const 2) Computable.id))
      (Computable.const none)
    have hrun : Partrec fun p : ℚ ↦ ((gate p : Part ℚ).bind (fun q ↦ g₀ q)).map (· / 2) :=
      ((Computable.ofOption hgate).bind (hg₀.1.comp Computable.snd).to₂).map
        (computable_rat_div.comp Computable.snd (Computable.const 2)).to₂
    refine hrun.of_eq fun p ↦ ?_
    ext r; rw [Part.mem_map_iff, hg_mem]
    by_cases h : 0 ≤ p ∧ p < 1 / 2
    · have hge : gate p = some (2 * p) := by
        dsimp only [gate]
        rw [show (decide (0 ≤ p) && decide (p < 1 / 2)) = true by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h]
        rfl
      rw [hge]; constructor
      · rintro ⟨a, ha, rfl⟩; rw [Part.coe_some] at ha
        obtain ⟨b, hb, hba⟩ := Part.mem_bind_iff.mp ha
        rw [Part.mem_some_iff] at hb; subst hb; exact ⟨h, a, hba, rfl⟩
      · rintro ⟨_, s, hs, rfl⟩
        exact ⟨s, Part.mem_bind_iff.mpr ⟨2 * p, Part.mem_some _, hs⟩, rfl⟩
    · have hge : gate p = none := by
        dsimp only [gate]
        rw [show (decide (0 ≤ p) && decide (p < 1 / 2)) = false by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          exact not_and_or.mp h]
        rfl
      rw [hge]; constructor
      · rintro ⟨a, ha, _⟩; rw [Part.coe_none] at ha
        obtain ⟨_, hb, _⟩ := Part.mem_bind_iff.mp ha
        exact False.elim ((Part.notMem_none _) hb)
      · rintro ⟨hp, _⟩; exact False.elim (h hp)
  have hg_trans : IsQTranslationFun g β (1 / 2) := by
    refine ⟨hg_part, ?_, ?_, ?_⟩
    · intro p r hr; obtain ⟨⟨hp0, hp_half⟩, s, hs, rfl⟩ := hg_mem.mp hr
      have hs_b := hg₀.range_bounds hs
      exact ⟨hp0, by linarith, by linarith [hs_b.1], by linarith [hs_b.2]⟩
    · intro p hp
      have hp_half : p < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by push_cast; linarith [hp.2, hβ_lt])
      have h2p : 2 * p ∈ leftCut β₀ :=
        ⟨by linarith [hp.1], by push_cast; dsimp [β] at hp; linarith [hp.2]⟩
      obtain ⟨s, hs_mem, hs_lt⟩ := hg₀.exists_mem_lt h2p
      exact ⟨s / 2, hg_mem.mpr ⟨⟨hp.1, hp_half⟩, s, hs_mem, rfl⟩, by push_cast; linarith⟩
    · have hmap_tend : Filter.Tendsto (fun p : ℚ ↦ 2 * p)
          (Filter.comap (Rat.cast : ℚ → ℝ) (𝓝[<] β))
          (Filter.comap (Rat.cast : ℚ → ℝ) (𝓝[<] β₀)) := by
        rw [Filter.tendsto_comap_iff]
        have hmul_tend : Filter.Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[<] β) (𝓝[<] β₀) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : x < β) ↦ ?_⟩
          · have hcont : Filter.Tendsto (fun x : ℝ ↦ 2 * x) (𝓝 β) (𝓝 β₀) := by
              rw [show β₀ = 2 * β by dsimp [β]; ring]
              exact (continuousAt_const.mul continuousAt_id).tendsto
            exact hcont.mono_left nhdsWithin_le_nhds
          · change 2 * x < β₀; dsimp [β] at hx; linarith
        exact (hmul_tend.comp Filter.tendsto_comap).congr'
          (Filter.Eventually.of_forall fun p ↦ by
            dsimp only [Function.comp_apply]; push_cast; rfl)
      have hdiv_tend : Filter.Tendsto (fun p : ℚ ↦ (evalOrZero (g₀ (2 * p)) : ℝ) / 2)
          (Filter.comap (Rat.cast : ℚ → ℝ) (𝓝[<] β)) (𝓝 (1 / 2 : ℝ)) := by
        simpa [one_div] using (hg₀.2.2.2.comp hmap_tend).div_const 2
      refine hdiv_tend.congr' (Filter.eventually_comap.mpr ?_)
      have hioo : Set.Ioo (0 : ℝ) β ∈ 𝓝[<] β := by
        rw [show Set.Ioo (0 : ℝ) β = Set.Iio β ∩ Set.Ioi 0 by ext; exact and_comm]
        exact inter_mem_nhdsWithin _ (Ioi_mem_nhds hβ_pos)
      filter_upwards [hioo] with x ⟨hx0, hxβ⟩ p rfl
      have hp0 : 0 ≤ p := Rat.cast_nonneg.mp hx0.le
      have hp_half : p < 1 / 2 := Rat.cast_lt (K := ℝ).mp (by push_cast; linarith [hxβ, hβ_lt])
      have h2p : 2 * p ∈ leftCut β₀ := ⟨by linarith, by push_cast; dsimp [β] at hxβ; linarith⟩
      obtain ⟨s, hs_mem, _⟩ := hg₀.exists_mem_lt h2p
      change (evalOrZero (g₀ (2 * p)) : ℝ) / 2 = (evalOrZero (g p) : ℝ)
      rw [evalOrZero_of_mem hs_mem,
        evalOrZero_of_mem (hg_mem.mpr ⟨⟨hp0, hp_half⟩, s, hs_mem, rfl⟩)]
      push_cast; rfl
  refine ⟨g, β, c₀, hβ_pos, hβ_lt, hβ_not_lce, hg_trans, fun p hp r hr ↦ ?_,
    fun p r hr ↦ (hg_mem.mp hr).1.2⟩
  obtain ⟨_, s, hs_mem, rfl⟩ := hg_mem.mp hr
  have h2p : 2 * p ∈ leftCut β₀ :=
    ⟨by linarith [hp.1], by push_cast; dsimp [β] at hp; linarith [hp.2]⟩
  have hc_s := hc₀ (2 * p) h2p s hs_mem
  push_cast at hc_s ⊢; dsimp [β]; linarith
/-- Counterexample showing strict inequality in the first-argument bound for `step2F` fails for
$\alpha = 1/2 \in (0, 1)$, non-left-c.e. $\beta \in (0, 1/2)$, and $0 \le r_1 = 1/8 < r_2 = 1/4 <
1$ when $P(r_1, 0) = P(r_2, 0) = [0]$. -/
theorem counterexample_step2F_strict_first_arg :
    ∃ (g : ℚ →. ℚ) (α β c : ℝ) (q : ℕ → ℚ) (K n : ℕ) (r₁ r₂ v₁ v₂ : ℚ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ ¬ IsLeftComputableReal β ∧
      SolovayReducibleVia g α β ∧ IsQTranslationFun g β α ∧
      (∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ))) ∧
      IsSolovayDomEnum g q ∧ 1 < K ∧ c < ((2 : ℚ) ^ K : ℝ) ∧
      (r₂, n) ∈ domainDBeta β ∧ (step2F g q K r₂ n).Dom ∧ 0 ≤ r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧
      [0] ∈ chainP q r₁ n ∧ [0] ∈ chainP q r₂ n ∧
      v₁ ∈ step2F g q K r₁ n ∧ v₂ ∈ step2F g q K r₂ n ∧
      v₂ - v₁ = (2 : ℚ) ^ K * (r₂ - r₁) ∧ ¬ (v₂ - v₁ < (2 : ℚ) ^ K * (r₂ - r₁)) := by
  obtain ⟨g, β, c, hβ0, hβ_half, hβ_not_lce, hg, hc, _⟩ := exists_nonleftce_solovay_on_half
  obtain ⟨q, hq⟩ := exists_isSolovayDomEnum hβ0 hg
  obtain ⟨k, hk⟩ := exists_nat_gt c
  let K : ℕ := k + 2
  have hc_lt_d : c < ((2 : ℚ) ^ K : ℝ) := by
    have hnat : k < 2 ^ K := (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (by omega : k + 1 ≤ K)).trans (Nat.lt_two_pow_self (n := K))
    push_cast; exact hk.trans (by exact_mod_cast hnat)
  have hcand0 : ∀ {r : ℚ}, 0 ≤ r → stageIdxCandidates q r 0 = [0] := fun {r} hr0 ↦ by
    simp [stageIdxCandidates, hq.zero, hr0]
  have hchain0 : ∀ {r : ℚ}, 0 ≤ r → stageChainCandidates q r 0 = [0] := fun {r} hr0 ↦ by
    simp [stageChainCandidates, hcand0 hr0, hq.zero]
  have hvb0 : ∀ {r : ℚ}, 0 ≤ r → r < 1 → validChainBool q r 0 0 = true := fun {r} hr0 hr1 ↦ by
    dsimp only [validChainBool]; rw [hchain0 hr0]
    simp only [List.head?_cons, decide_true, validChainStepsBool, List.getLast?_singleton,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; norm_num; exact ⟨hr0, hr1⟩
  have hval0 : ∀ {r : ℚ}, 0 ≤ r → r < 1 →
      [0] ∈ chainP q r 0 ∧ gTildeAtIdx g q 0 + (2 : ℚ) ^ K * r ∈ step2F g q K r 0 :=
    fun {r} hr0 hr1 ↦ by
      have hcs : chainSearchDom q r 0 := ⟨0, hvb0 hr0 hr1⟩
      have hstop := Nat.eq_zero_of_le_zero (chainStopStage_le hcs (hvb0 hr0 hr1))
      have hP := chainP_mem_of_chainSearchDom hcs
      have hmem := step2F_mem_of_chainSearchDom (g := g) (K := K) hcs
      rw [hstop, hchain0 hr0] at hP; rw [hstop] at hmem; dsimp only [step2FStageVal] at hmem
      rw [hcand0 hr0] at hmem; exact ⟨hP, by simpa [ratListMin, hq.zero] using hmem⟩
  obtain ⟨hP₁, hv₁⟩ := hval0 (r := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨hP₂, hv₂⟩ := hval0 (r := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨g, 1 / 2, β, c, q, K, 0, 1 / 8, 1 / 4,
    gTildeAtIdx g q 0 + (2 : ℚ) ^ K * (1 / 8), gTildeAtIdx g q 0 + (2 : ℚ) ^ K * (1 / 4),
    by norm_num, by norm_num, hβ0, by linarith, hβ_not_lce, ⟨hg, c, hc⟩, hg, hc, hq, by omega,
    hc_lt_d, ⟨by norm_num, by push_cast; norm_num; linarith⟩, hv₂.fst, by norm_num, by norm_num,
    by norm_num, hP₁, hP₂, hv₁, hv₂, by ring, by linarith⟩
/-- Solovay lower bound $\alpha - f(r, n)\downarrow < c(\beta - r)$ for $c < 2^K$ and
$r \in \mathrm{LC}(\beta)$. -/
theorem step2F_solovay_bound {g : ℚ →. ℚ} {α β c : ℝ}
    (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K)
    {r : ℚ} (hr : r ∈ leftCut β) (n : ℕ) :
    (step2F g q K r n).Dom ∧ ∀ v ∈ step2F g q K r n, α - (v : ℝ) < c * (β - (r : ℝ)) := by
  have hβ : 0 < β := (Rat.cast_nonneg.mpr hr.1).trans_lt hr.2
  have hrb := hr.2.trans_le (le_maxDomThreshold_of_isQTranslationFun hg)
  refine ⟨(step2F_dom_of_lt_maxDomThreshold hβ hg hq K hr.1 hrb n).2, fun v hv ↦ ?_⟩
  obtain ⟨_, i, _, hqi_0, hqi_r, hv_eq⟩ := exists_eq_of_mem_step2F hv
  have hgt_bd := gTildeAtIdx_solovay_bound hg hc hq ⟨hqi_0, (Rat.cast_le.mpr hqi_r).trans_lt hr.2⟩
  have hgt_sol := hgt_bd.2.1.trans_lt hgt_bd.2.2
  have hv_real : (v : ℝ) = (gTildeAtIdx g q i : ℝ) + (2 : ℝ) ^ K * ((r : ℝ) - (q i : ℝ)) := by
    rw [hv_eq]; push_cast; rfl
  nlinarith [sub_nonneg.mpr (Rat.cast_le (K := ℝ).mpr hqi_r)]
end Claim2

end Papers.arxiv_2410_15563
