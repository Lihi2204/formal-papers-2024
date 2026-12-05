module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case1Delta

/-!
# Case 1-Safe Border Subcases ($1\delta$, $1\pi$, $1\alpha\beta F$, $1\beta$, $1\alpha 1\text{--}3$)

Formalization of the border-reduction subcases of Case 1-safe in Alice's winning $4$-coloring
strategy on $P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3, Figures 6–8), reached after Bob
plays an interior safe or sound vertex when no special configurations remain, no sound vertices
remain after Bob's move, all interior block vertices are colored, and an uncolored vertex exists.

## Main declarations

- `case1_safe_borders`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Case 1-safe (Cases $1\delta 1$, $1\delta 2$, $1\pi$,
$1\alpha\beta F1$, $1\alpha\beta F2$, $1\beta$, $1\alpha 1$, $1\alpha 2$, and $1\alpha 3$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Shared Transition Helpers for Case 1-Safe Borders -/

section SafeBorderHelpers

/-- An interior block column `vB.2` cannot become a left or right border in any proper extension. -/
private lemma not_border_vB_of_ext {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u x, c u = some x → c₂ u = some x) {j : Fin n}
    (hin : InBlock c j ∧ ¬ IsLeftBorder c j ∧ ¬ IsRightBorder c j) :
    ¬ IsLeftBorder c₂ j ∧ ¬ IsRightBorder c₂ j := by
  refine ⟨fun hlb ↦ hin.2.1 ⟨hin.1, hlb.2.1, colEmpty_of_ext_rev hext hlb.2.2⟩, fun hrb ↦ ?_⟩
  have hemp_r : ColEmpty c ((j : ℤ) + 1) := colEmpty_of_ext_rev hext hrb.2.2.1
  by_cases hl : 0 < j.val ∧ ColEmpty c ((j : ℤ) - 1)
  · exact hin.2.1 ⟨hin.1, hl.1, hl.2⟩
  · exact hin.2.2 ⟨hin.1, hrb.2.1, hemp_r, hl⟩

/-- Master assembler for Case 1-safe border moves when `specials = []`, no sound vertex survives
Bob's interior move, and Alice plays in an empty column `vA.2` outside all blocks. -/
private lemma safeBorders_assemble {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (h : ValidGridState c docs []) {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    (docs₁ : DoctorMap n) (S₁ : List SpecialConfig)
    (hvd₁ : ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hsound₁ : ∀ v, IsSoundVertex docs₁ v →
      InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2)
    (hS₁ : ∀ sp ∈ S₁,
      sp.Valid (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ ∨
      DeltaDissolvable (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ sp)
    (hnew : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2) ∨
      IsSoundVertex docs₁ (r, vA.2) ∨ IsSickVertex S₁ (r, vA.2))
    (hdoc_border : ∀ (r : Fin 4) (k : Fin n), k ≠ vB.2 → k ≠ vA.2 →
      (IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) k ∨
        IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) k) →
      IsDoctor docs₁ (r, k) → False)
    (hrb_vA : IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 true)
    (hlb_vA : IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 false)
    (hprop5_vA : IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      IsBetaBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 false) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    hc₁.update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  have hnb_vB := not_border_vB_of_ext hext hin
  refine aliceRestores_of_step h hB hA docs₁ S₁ hvd₁ hsound₁ hS₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r k hk
    rcases h.block_status r hk with hs | hsd | ⟨_, hm, _⟩
    · exact Or.inl (hs.mono hc₂ hext)
    · have hs1 : IsSafeVertex c₁ (r, k) := by
        by_contra hns1
        obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hsd
        exact hnoSound (r, k) (by
          rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₁ docs (r, k) d₁ d₂).mpr ⟨hns1, hd⟩]; rfl)
      exact Or.inl (hs1.mono hc₂ (ext_of_move hA))
    · simp at hm
  · rintro r k (rfl | rfl) hnb
    · exact False.elim (hnb hin.1)
    · exact hnew r
  · rintro r k ⟨d₁, d₂⟩ _ _ _ hd hns₂
    exfalso
    have hns₁ : ¬ IsSafeVertex c₁ (r, k) := fun hs₁ ↦ hns₂ (hs₁.mono hc₂ (ext_of_move hA))
    exact hnoSound (r, k) (by
      rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₁ docs (r, k) d₁ d₂).mpr ⟨hns₁, hd⟩]; rfl)
  · intro r k hkB hkA hbd hd
    exact False.elim (hdoc_border r k hkB hkA hbd hd)
  · rintro k (rfl | rfl) hrb
    · exact False.elim (hnb_vB.2 hrb)
    · exact hrb_vA hrb
  · rintro k (rfl | rfl) hlb
    · exact False.elim (hnb_vB.1 hlb)
    · exact hlb_vA hlb
  · rintro k (rfl | rfl) hlb
    · exact False.elim (hnb_vB.1 hlb)
    · exact Or.inl (hprop5_vA hlb)
  · intro _ _ _ _ sp hm; simp at hm

/-- Specialized merge assembler for Case 1-safe border subcases where `vA.2` merges two nonempty
columns (so `vA.2` is not a border in `c₂`), every vertex of `vA.2` except `p = (rp, vA.2)` is
safe, and `p` becomes conditionally sound with doctors `d₁, d₂` not lying on any border column. -/
private lemma safeBorders_merge_one_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (h : ValidGridState c docs []) {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    (hnb_vA : ¬ IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 ∧
      ¬ IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2)
    {rp : Fin 4} {d₁ d₂ : Fin 4 × Fin n}
    (hother : ∀ r : Fin 4, r ≠ rp →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2))
    (hne : d₁ ≠ d₂)
    (hadj₁ : (pathGraph 4 □ pathGraph n).Adj (rp, vA.2) d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj (rp, vA.2) d₂)
    (hc₁ : Function.update (Function.update c vB (some aB)) vA (some aA) d₁ = none)
    (hc₂ : Function.update (Function.update c vB (some aB)) vA (some aA) d₂ = none)
    (hs₁ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁)
    (hs₂ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂)
    (hd₁_nb : d₁.2 = vA.2 ∨
      (¬ IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁.2 ∧
        ¬ IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁.2))
    (hd₂_nb : d₂.2 = vA.2 ∨
      (¬ IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂.2 ∧
        ¬ IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  let p : Fin 4 × Fin n := (rp, vA.2)
  by_cases hsp : IsSafeVertex c₂ p
  · refine safeBorders_assemble h hB hA hnoSound hin (fun _ ↦ none) []
      (validDoctorMap_empty c₂) (fun _ hs ↦ by simp at hs) (by simp)
      (fun r ↦ if hr : r = rp then Or.inl (hr ▸ hsp) else Or.inl (hother r hr))
      (fun _ _ _ _ _ ⟨_, _, _, hq, _⟩ ↦ by cases hq)
      (fun hrb ↦ False.elim (hnb_vA.2 hrb)) (fun hlb ↦ False.elim (hnb_vA.1 hlb))
      (fun hlb ↦ False.elim (hnb_vA.1 hlb))
  · let docs₁ : DoctorMap n := Function.update (fun _ ↦ none) p (some (d₁, d₂))
    have hvd₁ : ValidDoctorMap c₂ docs₁ :=
      validDoctorMap_update_some (validDoctorMap_empty c₂) hsp hne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂
        (fun ⟨q, _, _, hq, _⟩ ↦ by
          by_cases hqp : q = p <;> simp [Function.update, hqp] at hq)
        (fun ⟨q, _, _, hq, _⟩ ↦ by
          by_cases hqp : q = p <;> simp [Function.update, hqp] at hq)
    have hne_vA : ¬ ColEmpty c₂ vA.2 := not_colEmpty_of_colAt_eq_some
      (show colAt c₂ vA.1 vA.2 = some aA by rw [colAt_fin]; simp [c₂])
    refine safeBorders_assemble h hB hA hnoSound hin docs₁ [] hvd₁ ?_ (by simp) ?_ ?_
      (fun hrb ↦ False.elim (hnb_vA.2 hrb)) (fun hlb ↦ False.elim (hnb_vA.1 hlb))
      (fun hlb ↦ False.elim (hnb_vA.1 hlb))
    · intro v hv
      have hvp : v = p := by
        by_contra hne'; rw [isSoundVertex_iff] at hv
        simp [docs₁, Function.update_of_ne hne'] at hv
      rw [hvp]; exact Or.inl hne_vA
    · intro r
      by_cases hr : r = rp
      · subst hr; exact Or.inr (Or.inl (by rw [isSoundVertex_iff]; simp [docs₁, p]))
      · exact Or.inl (hother r hr)
    · rintro r k _ hkA hbd ⟨q, x, y, hq, hxy⟩
      have hqp : q = p := by
        by_contra hne'; simp [docs₁, Function.update_of_ne hne'] at hq
      subst hqp; simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      rcases hxy with h1 | h2
      · have hk1 : k = d₁.2 := congrArg Prod.snd h1
        rw [hk1] at hkA hbd; exact hd₁_nb.elim hkA fun hnb ↦ hbd.elim hnb.1 hnb.2
      · have hk2 : k = d₂.2 := congrArg Prod.snd h2
        rw [hk2] at hkA hbd; exact hd₂_nb.elim hkA fun hnb ↦ hbd.elim hnb.1 hnb.2

/-- A border `j` in `c₁` is also a border in `c`, since Bob played strictly inside a block. -/
private lemma isBorderInDir_c_of_c1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight) :
    IsBorderInDir c j isRight ∧ j ≠ vB.2 := by
  let c₁ := Function.update c vB (some aB)
  have hext : ∀ u x, c u = some x → c₁ u = some x := ext_of_move hB
  have hnb_vB := not_border_vB_of_ext hext hin
  have hjne : j ≠ vB.2 := by
    rintro rfl; cases isRight
    · exact hnb_vB.1 hj
    · exact hnb_vB.2 hj
  have hagree : ∀ r : Fin 4, c₁ (r, j) = c (r, j) := fun r ↦
    Function.update_of_ne (fun h' ↦ hjne (congrArg Prod.snd h')) _ _
  have hne_c : ¬ ColEmpty c j := fun hemp ↦ hj.not_colEmpty fun r ↦ by
    rw [colAt_fin c₁, hagree r, ← colAt_fin c]; exact hemp r
  cases isRight
  · exact ⟨⟨Or.inl hne_c, hj.2.1, colEmpty_of_ext_rev hext hj.2.2⟩, hjne⟩
  · refine ⟨⟨Or.inl hne_c, hj.2.1, colEmpty_of_ext_rev hext hj.2.2.1, fun ⟨hjpos, hemp_l⟩ ↦ ?_⟩,
      hjne⟩
    have hvB_ne : ((j : ℤ) - 1) ≠ (vB.2 : ℤ) := by
      intro heq
      have hlt : vB.2.val + 1 < n := by omega
      exact hin.1.elim (fun hne ↦ hne (heq ▸ hemp_l)) fun ⟨hlast, _, _⟩ ↦ by omega
    exact hj.2.2.2 ⟨hjpos, colEmpty_update_of_ne hvB_ne hemp_l⟩

/-- Every empty column `j + d` facing a border `(j, isRight)` in `c₁` lies strictly in `(0, n - 1)`
and outside all blocks of `c`. -/
private lemma border_next_bounds {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight) :
    let c₁ := Function.update c vB (some aB)
    let d := stepDir isRight
    (0 ≤ (j : ℤ) + d ∧ (j : ℤ) + d < n) ∧
    (0 ≤ (j : ℤ) + 2 * d ∧ (j : ℤ) + 2 * d < n) ∧
    ColEmpty c₁ ((j : ℤ) + d) ∧
    (∀ hb : 0 ≤ (j : ℤ) + d ∧ (j : ℤ) + d < n,
      ¬ InBlock c ⟨((j : ℤ) + d).toNat, by omega⟩) := by
  have ⟨hj0, _⟩ := isBorderInDir_c_of_c1 hB hin hj
  obtain ⟨hb1, hb2, hemp0, _, _⟩ := h.border_step_bounds hj0
  have hemp1 : ColEmpty (Function.update c vB (some aB)) ((j : ℤ) + stepDir isRight) := by
    cases isRight
    · simpa [stepDir_false, sub_eq_add_neg] using hj.2.2
    · simpa [stepDir_true] using hj.2.2.1
  refine ⟨hb1, hb2, hemp1, fun hb hblk ↦ ?_⟩
  let jNext : Fin n := ⟨((j : ℤ) + stepDir isRight).toNat, by omega⟩
  have hval : (jNext : ℤ) = (j : ℤ) + stepDir isRight := Int.toNat_of_nonneg hb.1
  rcases hblk with hne | ⟨hlast, _, _⟩
  · exact hne (hval.symm ▸ hemp0)
  · cases isRight <;> simp only [stepDir_true, stepDir_false] at hval hb2 <;> omega

/-- Every border `(j, isRight)` in `c₁` inherits `HasValidBorderConfig c₁ (fun _ ↦ none) j isRight`
when `hnoSound` holds. -/
private lemma border_valid_c1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight) :
    HasValidBorderConfig (Function.update c vB (some aB)) (fun _ ↦ none) j isRight := by
  let c₁ := Function.update c vB (some aB)
  have ⟨hj0, hjne⟩ := isBorderInDir_c_of_c1 hB hin hj
  have hemp : ColEmpty c₁ ((j : ℤ) + stepDir isRight) := by
    cases isRight
    · rw [stepDir_false, ← sub_eq_add_neg]; exact hj.2.2
    · rw [stepDir_true]; exact hj.2.2.1
  refine hasValidBorderConfig_of_ext_col_eq (h.proper.update_of_isLegalColorMove hB)
    (ext_of_move hB) h.validDocs (validDoctorMap_empty c₁)
    (fun r ↦ Function.update_of_ne (fun h' ↦ hjne (congrArg Prod.snd h')) _ _) hemp
    (fun r ⟨d₁, d₂⟩ hd hns₁ ↦ False.elim (hnoSound (r, j) (by
      rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₁ docs (r, j) d₁ d₂).mpr ⟨hns₁, hd⟩]; rfl)))
    (fun _ ⟨_, _, _, hq, _⟩ ↦ by cases hq) (h.border_valid hj0)

/-- Property (5) transfers to every left border `j` of `c₁` when `specials = []` and `hnoSound`. -/
private lemma leftBorder_prop5_c1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} (hlb : IsLeftBorder (Function.update c vB (some aB)) j) :
    IsBetaBorder (Function.update c vB (some aB)) j false ∨
      IsDeltaBorder (Function.update c vB (some aB)) j false ∨
      IsPiBorder (Function.update c vB (some aB)) j false ∨
      ∃ (hf : Bool) (a : Fin 4),
        colAt (Function.update c vB (some aB)) (flipRow hf 0) j = some a ∧
        colAt (Function.update c vB (some aB)) (flipRow hf 2) j = some a ∧
        colAt (Function.update c vB (some aB)) (flipRow hf 1) j = none ∧
        colAt (Function.update c vB (some aB)) (flipRow hf 3) j = none := by
  let c₁ := Function.update c vB (some aB)
  have ⟨hlb0, hjne⟩ := isBorderInDir_c_of_c1 hB hin (isRight := false) hlb
  have hp5 := leftBorder_prop5_of_ext_col_eq (specials₂ := []) h
    (h.proper.update_of_isLegalColorMove hB)
    (ext_of_move hB) (validDoctorMap_empty c₁)
    (fun r ↦ Function.update_of_ne (fun h' ↦ hjne (congrArg Prod.snd h')) _ _) hlb0 hlb
    (fun r ⟨d₁, d₂⟩ hd hns₁ ↦ False.elim (hnoSound (r, j) (by
      rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₁ docs (r, j) d₁ d₂).mpr ⟨hns₁, hd⟩]; rfl)))
    (fun _ ⟨_, _, _, hq, _⟩ ↦ by cases hq) (fun _ hm ↦ by simp at hm)
  rcases hp5 with hβ | ⟨_, _, _, _, _, _, _, _, _, _, hdoc⟩ | hδ | hπ | ⟨_, hm, _⟩ |
    ⟨hf, a, h0, h2, h1, h3, _, _⟩
  · exact Or.inl hβ
  · rcases hdoc with hd | hd <;> cases hd
  · exact Or.inr (Or.inl hδ)
  · exact Or.inr (Or.inr (Or.inl hπ))
  · simp at hm
  · exact Or.inr (Or.inr (Or.inr ⟨hf, a, h0, h2, h1, h3⟩))

/-- Extracts the adjacent empty column `jNext = j + stepDir isRight : Fin n` together with its
integer coordinate identities `jNext - d = j` and `jNext + d = j + 2 * d`. -/
private lemma border_next_col {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight) :
    let d := stepDir isRight
    ∃ jNext : Fin n,
      (jNext : ℤ) = (j : ℤ) + d ∧
      (jNext : ℤ) - d = (j : ℤ) ∧
      (jNext : ℤ) + d = (j : ℤ) + 2 * d ∧
      ColEmpty (Function.update c vB (some aB)) ((j : ℤ) + d) ∧
      (0 ≤ (j : ℤ) + d ∧ (j : ℤ) + d < n) ∧
      (0 ≤ (j : ℤ) + 2 * d ∧ (j : ℤ) + 2 * d < n) := by
  obtain ⟨hb1, hb2, hemp1, _⟩ := border_next_bounds h hB hin hj
  let d := stepDir isRight
  let jNext : Fin n := ⟨((j : ℤ) + d).toNat, by omega⟩
  have hjN : (jNext : ℤ) = (j : ℤ) + d := Int.toNat_of_nonneg hb1.1
  exact ⟨jNext, hjN, by omega, by omega, hemp1, hb1, hb2⟩

/-- A column flanked by two nonempty columns is neither a left nor a right border. -/
private lemma not_border_of_flanked {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (hl : ¬ ColEmpty c ((j : ℤ) - 1)) (hr : ¬ ColEmpty c ((j : ℤ) + 1)) :
    ¬ IsLeftBorder c j ∧ ¬ IsRightBorder c j :=
  ⟨fun hlb ↦ hl hlb.2.2, fun hrb ↦ hr hrb.2.2.1⟩

/-- Helper turning `¬ ColEmpty c (j - d)` and `¬ ColEmpty c (j + d)` into `¬ IsLeftBorder ∧
¬ IsRightBorder`. -/
private lemma not_border_of_flanked_dir {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    {isRight : Bool} (hm : ¬ ColEmpty c ((j : ℤ) - stepDir isRight))
    (hp : ¬ ColEmpty c ((j : ℤ) + stepDir isRight)) :
    ¬ IsLeftBorder c j ∧ ¬ IsRightBorder c j := by
  cases isRight
  · simp only [stepDir_false, sub_neg_eq_add, ← sub_eq_add_neg] at hm hp
    exact not_border_of_flanked hp hm
  · simp only [stepDir_true] at hm hp
    exact not_border_of_flanked hm hp

end SafeBorderHelpers

/-! ### 2. Cases $1\delta$, $1\pi$, $1\alpha\beta F$, $1\beta$, and $1\alpha 1\text{--}3$ -/

section SafeBorderCases

/-- **Case $1\delta$** (`1δ1` and `1δ2`): a border `j` in Configuration $\delta$ in `c₁`. -/
private lemma case1_safe_delta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight)
    (hdelta : IsDeltaBorder (Function.update c vB (some aB)) j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hf, a, b, hab, h3j, h2j, h1j, _⟩ := hdelta
  obtain ⟨jNext, hjN, hjN_m, hjN_p, hemp1, _, _⟩ := border_next_col h hB hin hj
  let d := stepDir isRight
  by_cases h2p2 : colAt c₁ (flipRow hf 2) ((j : ℤ) + 2 * d) = some b
  · -- Case 1δ2: color `(flipRow hf 3, jNext)` with `b`, merging the two blocks.
    let vA : Fin 4 × Fin n := (flipRow hf 3, jNext)
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA b := by
      rw [isLegalColorMove_grid_flip_iff hf isRight]
      refine ⟨by rw [hjN]; exact hemp1 _, fun r' _ ↦ by rw [hjN, hemp1 _]; simp,
        by rw [hjN_m, h3j]; exact fun heq ↦ hab (Option.some.inj heq),
        by rw [hjN_p]; exact colAt_adj_vert_ne hc₁ (case1_adj_flipRow_23 hf) h2p2⟩
    let c₂ := Function.update c₁ vA (some b)
    have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
    have hnb_vA : ¬ IsLeftBorder c₂ jNext ∧ ¬ IsRightBorder c₂ jNext :=
      not_border_of_flanked_dir (isRight := isRight)
        (by rw [hjN_m]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h1j))
        (by rw [hjN_p]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h2p2))
    have hc₂_3N : colAt c₂ (flipRow hf 3) jNext = some b := by rw [colAt_fin]; simp [c₂, vA]
    have hc₂_2N : colAt c₂ (flipRow hf 2) jNext = none := by
      rw [colAt_update]; split_ifs with h'
      · have := (flipRow_inj hf).mp h'.1; simp at this
      · rw [hjN]; exact hemp1 _
    have hc₂_0N : colAt c₂ (flipRow hf 0) jNext = none := by
      rw [colAt_update]; split_ifs with h'
      · have := (flipRow_inj hf).mp h'.1; simp at this
      · rw [hjN]; exact hemp1 _
    have hs2 : IsSafeVertex c₂ (flipRow hf 2, jNext) :=
      isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := d) (by rw [pathGraph_adj]; decide)
        (stepDir_eq_cases isRight) hc₂_3N (by rw [hjN_p]; exact colAt_mono hextA h2p2)
    refine safeBorders_merge_one_patient h hB hA hnoSound hin hnb_vA
      (rp := flipRow hf 1) (d₁ := (flipRow hf 0, jNext)) (d₂ := (flipRow hf 2, jNext))
      ?_ ?_ (boxProd_adj_left.mpr (adj_flipRow_10 hf))
      (boxProd_adj_left.mpr (case1_adj_flipRow_12 hf))
      (by change c₂ _ = none; rwa [← colAt_fin c₂])
      (by change c₂ _ = none; rwa [← colAt_fin c₂])
      (isSafeVertex_of_flip_row c₂ hf jNext (Or.inl rfl)) hs2 (Or.inl rfl) (Or.inl rfl)
    · intro r hr
      rw [← flipRow_flipRow hf r] at hr ⊢
      rcases fin4_eq_cases (flipRow hf r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
      · exact isSafeVertex_of_flip_row c₂ hf jNext (Or.inl rfl)
      · exact False.elim (hr rfl)
      · exact hs2
      · exact isSafeVertex_of_flip_row c₂ hf jNext (Or.inr rfl)
    · intro heq; have := (flipRow_inj hf).mp (Prod.mk.inj heq).1; simp at this
  · -- Case 1δ1: color `(flipRow hf 2, jNext)` with `b` (β-border or merge).
    let vA : Fin 4 × Fin n := (flipRow hf 2, jNext)
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA b := by
      rw [isLegalColorMove_grid_flip_iff hf isRight]
      exact ⟨by rw [hjN]; exact hemp1 _, fun r' _ ↦ by rw [hjN, hemp1 _]; simp,
        by rw [hjN_m, h2j]; simp, by rw [hjN_p]; exact h2p2⟩
    let c₂ := Function.update c₁ vA (some b)
    have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
    have hc₂_2N : colAt c₂ (flipRow hf 2) jNext = some b := by rw [colAt_fin]; simp [c₂, vA]
    have hc₂_1N : colAt c₂ (flipRow hf 1) jNext = none := by
      rw [colAt_update]; split_ifs with h'
      · have := (flipRow_inj hf).mp h'.1; simp at this
      · rw [hjN]; exact hemp1 _
    have hbeta : IsBetaBorder c₂ jNext isRight :=
      ⟨hf, b, hc₂_2N, hc₂_1N, Or.inl (by rw [hjN_m]; exact colAt_mono hextA h1j)⟩
    have hne_prev : ¬ ColEmpty c₂ ((jNext : ℤ) - d) := by
      rw [hjN_m]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h1j)
    refine safeBorders_assemble h hB hA hnoSound hin (fun _ ↦ none) []
      (validDoctorMap_empty c₂) (fun _ hs ↦ by simp at hs) (by simp)
      (fun r ↦ Or.inl ((observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inl hbeta)) r).resolve_right (by simp)))
      (fun _ _ _ _ _ ⟨_, _, _, hq, _⟩ ↦ by cases hq) ?_ ?_ ?_
    · intro hrb
      cases isRight
      · simp only [d, stepDir_false, sub_neg_eq_add] at hne_prev
        exact False.elim (hne_prev hrb.2.2.1)
      · exact Or.inr (Or.inl hbeta)
    · intro hlb
      cases isRight
      · exact Or.inr (Or.inl hbeta)
      · simp only [d, stepDir_true] at hne_prev
        exact False.elim (hne_prev hlb.2.2)
    · intro hlb
      cases isRight
      · exact hbeta
      · simp only [d, stepDir_true] at hne_prev
        exact False.elim (hne_prev hlb.2.2)

/-- **Case $1\pi$**: a border `j` in Configuration $\pi$ in `c₁`. -/
private lemma case1_safe_pi {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight)
    (hpi : IsPiBorder (Function.update c vB (some aB)) j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hf, a, b, _, hab, _, _, h0j, _, _, _, h1p2, _⟩ := hpi
  obtain ⟨jNext, hjN, hjN_m, hjN_p, hemp1, _, _⟩ := border_next_col h hB hin hj
  let d := stepDir isRight
  let vA : Fin 4 × Fin n := (flipRow hf 0, jNext)
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA b := by
    rw [isLegalColorMove_grid_flip_iff hf isRight]
    refine ⟨by rw [hjN]; exact hemp1 _, fun r' _ ↦ by rw [hjN, hemp1 _]; simp,
      by rw [hjN_m, h0j]; exact fun heq ↦ hab (Option.some.inj heq),
      by rw [hjN_p]; exact colAt_adj_vert_ne hc₁ (adj_flipRow_10 hf) h1p2⟩
  let c₂ := Function.update c₁ vA (some b)
  have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
  have hnb_vA : ¬ IsLeftBorder c₂ jNext ∧ ¬ IsRightBorder c₂ jNext :=
    not_border_of_flanked_dir (isRight := isRight)
      (by rw [hjN_m]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h0j))
      (by rw [hjN_p]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h1p2))
  have hc₂_0N : colAt c₂ (flipRow hf 0) jNext = some b := by rw [colAt_fin]; simp [c₂, vA]
  have hc₂_1N : colAt c₂ (flipRow hf 1) jNext = none := by
    rw [colAt_update]; split_ifs with h'
    · have := (flipRow_inj hf).mp h'.1; simp at this
    · rw [hjN]; exact hemp1 _
  have hc₂_3N : colAt c₂ (flipRow hf 3) jNext = none := by
    rw [colAt_update]; split_ifs with h'
    · have := (flipRow_inj hf).mp h'.1; simp at this
    · rw [hjN]; exact hemp1 _
  have hs1 : IsSafeVertex c₂ (flipRow hf 1, jNext) :=
    isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := d) (by rw [pathGraph_adj]; decide)
      (stepDir_eq_cases isRight) hc₂_0N (by rw [hjN_p]; exact colAt_mono hextA h1p2)
  refine safeBorders_merge_one_patient h hB hA hnoSound hin hnb_vA
    (rp := flipRow hf 2) (d₁ := (flipRow hf 1, jNext)) (d₂ := (flipRow hf 3, jNext))
    ?_ ?_ (boxProd_adj_left.mpr (adj_flipRow_21 hf))
    (boxProd_adj_left.mpr (case1_adj_flipRow_23 hf))
    (by change c₂ _ = none; rwa [← colAt_fin c₂])
    (by change c₂ _ = none; rwa [← colAt_fin c₂]) hs1
    (isSafeVertex_of_flip_row c₂ hf jNext (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl)
  · intro r hr
    rw [← flipRow_flipRow hf r] at hr ⊢
    rcases fin4_eq_cases (flipRow hf r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
    · exact isSafeVertex_of_flip_row c₂ hf jNext (Or.inl rfl)
    · exact hs1
    · exact False.elim (hr rfl)
    · exact isSafeVertex_of_flip_row c₂ hf jNext (Or.inr rfl)
  · intro heq; have := (flipRow_inj hf).mp (Prod.mk.inj heq).1; simp at this

/-- **Case $1\alpha\beta F$** (`1αβF1` and `1αβF2`): a free border `j` in Configuration $\alpha$ or
$\beta$ in `c₁`. In both subcases Alice colors `(flipRow hf 1, j + d)` with `a`, yielding a new
$\beta$-border with flipped row orientation `!hf`. -/
private lemma case1_safe_free_ab {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight)
    (hfree : IsFreeBorder (Function.update c vB (some aB)) j isRight)
    (hab : IsAlphaBorder (Function.update c vB (some aB)) (fun _ ↦ none) j ∨
      IsBetaBorder (Function.update c vB (some aB)) j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hf, a, h2j, h1j_ne⟩ : ∃ (hf : Bool) (a : Fin 4),
      colAt c₁ (flipRow hf 2) j = some a ∧ colAt c₁ (flipRow hf 1) j ≠ some a := by
    rcases hab with ⟨hf, a, h0j, h2j, _, _, _⟩ | ⟨hf, a, h2j, h1j, _⟩
    · exact ⟨hf, a, h2j, colAt_adj_vert_ne hc₁ (case1_adj_flipRow_01 hf) h0j⟩
    · exact ⟨hf, a, h2j, by rw [h1j]; simp⟩
  obtain ⟨jNext, hjN, hjN_m, hjN_p, hemp1, _, _⟩ := border_next_col h hB hin hj
  have hemp2 : ColEmpty c₁ ((j : ℤ) + 2 * stepDir isRight) := hfree.2.2.2.2.2
  let d := stepDir isRight
  let vA : Fin 4 × Fin n := (flipRow hf 1, jNext)
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA a := by
    rw [isLegalColorMove_grid_flip_iff hf isRight]
    exact ⟨by rw [hjN]; exact hemp1 _, fun r' _ ↦ by rw [hjN, hemp1 _]; simp,
      by rw [hjN_m]; exact h1j_ne, by rw [hjN_p, hemp2 _]; simp⟩
  let c₂ := Function.update c₁ vA (some a)
  have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
  have hflip2 : flipRow (!hf) 2 = flipRow hf 1 := by rw [flipRow_not_eq]; rfl
  have hflip1 : flipRow (!hf) 1 = flipRow hf 2 := by rw [flipRow_not_eq]; rfl
  have hc₂_2N : colAt c₂ (flipRow (!hf) 2) jNext = some a := by
    rw [hflip2, colAt_fin]; simp [c₂, vA]
  have hc₂_1N : colAt c₂ (flipRow (!hf) 1) jNext = none := by
    rw [hflip1, colAt_update]; split_ifs with h'
    · have := (flipRow_inj hf).mp h'.1; simp at this
    · rw [hjN]; exact hemp1 _
  have hbeta : IsBetaBorder c₂ jNext isRight :=
    ⟨!hf, a, hc₂_2N, hc₂_1N, Or.inl (by rw [hflip1, hjN_m]; exact colAt_mono hextA h2j)⟩
  have hne_prev : ¬ ColEmpty c₂ ((jNext : ℤ) - d) := by
    rw [hjN_m]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h2j)
  refine safeBorders_assemble h hB hA hnoSound hin (fun _ ↦ none) []
    (validDoctorMap_empty c₂) (fun _ hs ↦ by simp at hs) (by simp)
    (fun r ↦ Or.inl ((observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inl hbeta)) r).resolve_right (by simp)))
    (fun _ _ _ _ _ ⟨_, _, _, hq, _⟩ ↦ by cases hq) ?_ ?_ ?_
  · intro hrb
    cases isRight
    · simp only [d, stepDir_false, sub_neg_eq_add] at hne_prev
      exact False.elim (hne_prev hrb.2.2.1)
    · exact Or.inr (Or.inl hbeta)
  · intro hlb
    cases isRight
    · exact Or.inr (Or.inl hbeta)
    · simp only [d, stepDir_true] at hne_prev
      exact False.elim (hne_prev hlb.2.2)
  · intro hlb
    cases isRight
    · exact hbeta
    · simp only [d, stepDir_true] at hne_prev
      exact False.elim (hne_prev hlb.2.2)

/-- **Case $1\beta$**: a non-free border `j` in Configuration $\beta$ in `c₁`. -/
private lemma case1_safe_beta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir (Function.update c vB (some aB)) j isRight)
    (hnfree : ¬ IsFreeBorder (Function.update c vB (some aB)) j isRight)
    (hbeta : IsBetaBorder (Function.update c vB (some aB)) j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hf, a, h2j, h1j, hprev⟩ := hbeta
  obtain ⟨jNext, hjN, hjN_m, hjN_p, hemp1, hb1, hb2⟩ := border_next_col h hB hin hj
  let d := stepDir isRight
  have hne2 : ¬ ColEmpty c₁ ((j : ℤ) + 2 * d) := fun hemp2 ↦
    hnfree ⟨hb1.1, hb1.2, hb2.1, hb2.2, hemp1, hemp2⟩
  obtain ⟨b, hba, hbp2⟩ := exists_color_ne_two a
    ((colAt c₁ (flipRow hf 2) ((j : ℤ) + 2 * d)).getD a)
  have h2p2_ne : colAt c₁ (flipRow hf 2) ((j : ℤ) + 2 * d) ≠ some b := by
    cases hopt : colAt c₁ (flipRow hf 2) ((j : ℤ) + 2 * d) with
    | none => simp
    | some x => rw [hopt] at hbp2; exact fun heq ↦ hbp2 (Option.some.inj heq).symm
  let vA : Fin 4 × Fin n := (flipRow hf 2, jNext)
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA b := by
    rw [isLegalColorMove_grid_flip_iff hf isRight]
    exact ⟨by rw [hjN]; exact hemp1 _, fun r' _ ↦ by rw [hjN, hemp1 _]; simp,
      by rw [hjN_m, h2j]; exact fun heq ↦ hba (Option.some.inj heq).symm,
      by rw [hjN_p]; exact h2p2_ne⟩
  let c₂ := Function.update c₁ vA (some b)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    hc₁.update_of_isLegalColorMove hA
  have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
  have hne_jN : ¬ ColEmpty c₂ jNext := not_colEmpty_of_colAt_eq_some
    (show colAt c₂ (flipRow hf 2) jNext = some b by rw [colAt_fin]; simp [c₂, vA])
  have hnb_vA : ¬ IsLeftBorder c₂ jNext ∧ ¬ IsRightBorder c₂ jNext :=
    not_border_of_flanked_dir (isRight := isRight)
      (by rw [hjN_m]; exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h2j))
      (by rw [hjN_p]; exact not_colEmpty_of_ext hextA hne2)
  have hnb_j : ¬ IsLeftBorder c₂ j ∧ ¬ IsRightBorder c₂ j := by
    rcases hprev with hm1 | ⟨rfl, hj0⟩
    · exact not_border_of_flanked_dir (isRight := isRight)
        (not_colEmpty_of_colAt_eq_some (colAt_mono hextA hm1))
        (by rw [← hjN]; exact hne_jN)
    · refine ⟨fun hlb ↦ by have := hlb.2.1; omega, fun hrb ↦ ?_⟩
      have h1 : ((j : ℤ) + 1) = (jNext : ℤ) := by rw [hjN]; simp
      exact hne_jN (h1 ▸ hrb.2.2.1)
  have hjne : j ≠ jNext := fun heq ↦ by
    have := congrArg Fin.val heq; have := stepDir_ne_zero isRight; omega
  have hc₂_0N : c₂ (flipRow hf 0, jNext) = none := by
    rw [← colAt_fin c₂, colAt_update]; split_ifs with h'
    · have := (flipRow_inj hf).mp h'.1; simp at this
    · rw [hjN]; exact hemp1 _
  have hc₂_1j : c₂ (flipRow hf 1, j) = none := by
    dsimp only [c₂]
    rw [Function.update_of_ne (fun h' ↦ hjne (congrArg Prod.snd h')), ← colAt_fin c₁]
    exact h1j
  have hs1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
    ((observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inl ⟨hf, a, h2j, h1j, hprev⟩)) (flipRow hf 1)).resolve_right (by simp)).mono
      hc₂ hextA
  refine safeBorders_merge_one_patient h hB hA hnoSound hin hnb_vA
    (rp := flipRow hf 1) (d₁ := (flipRow hf 0, jNext)) (d₂ := (flipRow hf 1, j))
    ?_ (fun heq ↦ hjne (Prod.mk.inj heq).2.symm)
    (boxProd_adj_left.mpr (adj_flipRow_10 hf))
    (boxProd_adj_horiz_dir _ isRight (Or.inr hjN_m.symm))
    hc₂_0N hc₂_1j (isSafeVertex_of_flip_row c₂ hf jNext (Or.inl rfl)) hs1j
    (Or.inl rfl) (Or.inr hnb_j)
  intro r hr
  rw [← flipRow_flipRow hf r] at hr ⊢
  rcases fin4_eq_cases (flipRow hf r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
  · exact isSafeVertex_of_flip_row c₂ hf jNext (Or.inl rfl)
  · exact False.elim (hr rfl)
  · exact isSafeVertex_of_isSome (by simp [vA])
  · exact isSafeVertex_of_flip_row c₂ hf jNext (Or.inr rfl)

/-- **Case $1\alpha$** (`1α1`, `1α2`, `1α3`): an empty column `j + 1` separating an $\alpha$-border
column `j` from a left $\alpha$-border column `j + 2` (which has two uncolored vertices by
Property (5)). -/
private lemma case1_safe_alpha {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {j : Fin n} (hj2_lt : j.val + 2 < n)
    (hemp1 : ColEmpty (Function.update c vB (some aB)) ((j : ℤ) + 1))
    (halpha_j : IsAlphaBorder (Function.update c vB (some aB)) (fun _ ↦ none) j)
    (hprop5_j2 : ∃ (hf₂ : Bool) (a₂ : Fin 4),
      colAt (Function.update c vB (some aB)) (flipRow hf₂ 0) ((j : ℤ) + 2) = some a₂ ∧
      colAt (Function.update c vB (some aB)) (flipRow hf₂ 2) ((j : ℤ) + 2) = some a₂ ∧
      colAt (Function.update c vB (some aB)) (flipRow hf₂ 1) ((j : ℤ) + 2) = none ∧
      colAt (Function.update c vB (some aB)) (flipRow hf₂ 3) ((j : ℤ) + 2) = none) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hf₁, a₁, h0j, h2j, _, _, _⟩ := halpha_j
  obtain ⟨hf₂, a₂, h0j2, h2j2, h1j2, h3j2⟩ := hprop5_j2
  let j1 : Fin n := ⟨j.val + 1, by omega⟩
  let j2 : Fin n := ⟨j.val + 2, hj2_lt⟩
  have hj1_v : (j1 : ℤ) = (j : ℤ) + 1 := by simp [j1, Nat.cast_add]
  have hj2_v : (j2 : ℤ) = (j : ℤ) + 2 := by simp [j2, Nat.cast_add]
  have h1j_ne_a1 : colAt c₁ (flipRow hf₁ 1) j ≠ some a₁ :=
    colAt_adj_vert_ne hc₁ (case1_adj_flipRow_01 hf₁) h0j
  by_cases h1j2_a1 : colAt c₁ (flipRow hf₁ 1) j2 = some a₁
  · -- Columns `j` and `j + 2` are anti-aligned with color `a₁`!
    have hanti : colAt c₁ (flipRow hf₁ 0) j2 = none ∧ colAt c₁ (flipRow hf₁ 1) j2 = some a₁ ∧
        colAt c₁ (flipRow hf₁ 2) j2 = none ∧ colAt c₁ (flipRow hf₁ 3) j2 = some a₁ := by
      change colAt c₁ (flipRow hf₂ 0) ((j : ℤ) + 2) = some a₂ at h0j2
      change colAt c₁ (flipRow hf₂ 2) ((j : ℤ) + 2) = some a₂ at h2j2
      change colAt c₁ (flipRow hf₂ 1) ((j : ℤ) + 2) = none at h1j2
      change colAt c₁ (flipRow hf₂ 3) ((j : ℤ) + 2) = none at h3j2
      rw [← hj2_v] at h0j2 h2j2 h1j2 h3j2
      cases hf₁ <;> cases hf₂
      · simp only [flipRow_false] at h0j2 h2j2 h1j2 h3j2 h1j2_a1 ⊢
        rw [h1j2] at h1j2_a1; cases h1j2_a1
      · simp only [flipRow_false, flipRow_true] at h0j2 h2j2 h1j2 h3j2 h1j2_a1 ⊢
        have heq : a₂ = a₁ := Option.some.inj (h2j2.symm.trans h1j2_a1)
        exact ⟨h3j2, h1j2_a1, h1j2, heq ▸ h0j2⟩
      · simp only [flipRow_false, flipRow_true] at h0j2 h2j2 h1j2 h3j2 h1j2_a1 ⊢
        have heq : a₂ = a₁ := Option.some.inj (h2j2.symm.trans h1j2_a1)
        exact ⟨h3j2, h1j2_a1, h1j2, heq ▸ h0j2⟩
      · simp only [flipRow_true] at h0j2 h2j2 h1j2 h3j2 h1j2_a1 ⊢
        rw [h1j2] at h1j2_a1; cases h1j2_a1
    obtain ⟨b, hba, hb_r1j⟩ := exists_color_ne_two a₁ ((colAt c₁ (flipRow hf₁ 1) j).getD a₁)
    have h1j_ne_b : colAt c₁ (flipRow hf₁ 1) j ≠ some b := by
      cases hopt : colAt c₁ (flipRow hf₁ 1) j with
      | none => simp
      | some x => rw [hopt] at hb_r1j; exact fun heq ↦ hb_r1j (Option.some.inj heq).symm
    let vA : Fin 4 × Fin n := (flipRow hf₁ 1, j1)
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA b := by
      rw [isLegalColorMove_grid_flip_iff hf₁ true]
      simp only [stepDir_true, show (j1 : ℤ) - 1 = (j : ℤ) by omega,
        show (j1 : ℤ) + 1 = (j2 : ℤ) by omega]
      exact ⟨hj1_v ▸ hemp1 _, fun r' _ ↦ by rw [hj1_v, hemp1 _]; simp, h1j_ne_b,
        by rw [hanti.2.1]; exact fun heq ↦ hba (Option.some.inj heq).symm⟩
    let c₂ := Function.update c₁ vA (some b)
    have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
    have hnb_j1 : ¬ IsLeftBorder c₂ j1 ∧ ¬ IsRightBorder c₂ j1 :=
      not_border_of_flanked
        (by rw [show (j1 : ℤ) - 1 = (j : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h0j))
        (by rw [show (j1 : ℤ) + 1 = (j2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA hanti.2.1))
    by_cases h3emp : j.val + 3 < n ∧ ColEmpty c₁ ((j : ℤ) + 3)
    · -- Case 1α2: create `.D` at `(j, hf₁)`.
      let spNew : SpecialConfig := { kind := .D, col := j.val, hflip := hf₁ }
      have hsp_val : spNew.Valid c₂ (fun _ ↦ none) := by
        rw [SpecialConfig.valid_D_iff rfl]
        have hcol1_none : ∀ r : Fin 4, r ≠ flipRow hf₁ 1 → colAt c₂ r ((j : ℤ) + 1) = none := by
          intro r hr; rw [colAt_update]; split_ifs with h'
          · exact False.elim (hr h'.1)
          · exact hemp1 r
        have hcol2_eq : ∀ r : Fin 4, colAt c₂ r ((j : ℤ) + 2) = colAt c₁ r j2 := fun r ↦ by
          rw [colAt_update]; split_ifs with h'
          · dsimp [vA, j1] at h'; omega
          · rw [← hj2_v]
        refine ⟨h3emp.1, a₁, b, hba.symm, colAt_mono hextA h0j, colAt_mono hextA h2j,
          hcol1_none _ (fun h' ↦ by have := (flipRow_inj hf₁).mp h'; simp at this),
          by rw [← hj1_v, colAt_fin]; simp [c₂, vA, spNew],
          hcol1_none _ (fun h' ↦ by have := (flipRow_inj hf₁).mp h'; simp at this),
          hcol1_none _ (fun h' ↦ by have := (flipRow_inj hf₁).mp h'; simp at this),
          (hcol2_eq _).trans hanti.1, (hcol2_eq _).trans hanti.2.1,
          (hcol2_eq _).trans hanti.2.2.1, (hcol2_eq _).trans hanti.2.2.2,
          colEmpty_update_of_ne (by dsimp [vA, j1, spNew]; omega) h3emp.2,
          ?_, ?_⟩
        · rintro ⟨_, _, _, hq, _⟩; cases hq
        · rintro ⟨_, _, _, hq, _⟩; cases hq
      refine safeBorders_assemble h hB hA hnoSound hin (fun _ ↦ none) [spNew]
        (validDoctorMap_empty c₂) (fun _ hs ↦ by simp at hs)
        (fun sp hm ↦ Or.inl (List.mem_singleton.mp hm ▸ hsp_val)) ?_
        (fun _ _ _ _ _ ⟨_, _, _, hq, _⟩ ↦ by cases hq)
        (fun hrb ↦ False.elim (hnb_j1.2 hrb)) (fun hlb ↦ False.elim (hnb_j1.1 hlb))
        (fun hlb ↦ False.elim (hnb_j1.1 hlb))
      intro r
      rw [← flipRow_flipRow hf₁ r]
      rcases fin4_eq_cases (flipRow hf₁ r) with h' | h' | h' | h' <;> rw [h']
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inl rfl))
      · exact Or.inl (isSafeVertex_of_isSome (by simp [vA]))
      · exact Or.inr (Or.inr ⟨spNew, by simp, by
          rw [SpecialConfig.sickCoord_of_D rfl]; exact Prod.ext rfl hj1_v.symm⟩)
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inr rfl))
    · -- Case 1α3: column `j + 3` is nonempty or out of bounds, so `j + 2` is not a border in `c₂`.
      have hnb_j2 : ¬ IsLeftBorder c₂ j2 ∧ ¬ IsRightBorder c₂ j2 := by
        refine ⟨fun hlb ↦ ?_, fun hrb ↦ ?_⟩
        · have hne1 : ¬ ColEmpty c₂ ((j2 : ℤ) - 1) := by
            rw [show (j2 : ℤ) - 1 = (j1 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some
              (show colAt c₂ (flipRow hf₁ 1) j1 = some b by rw [colAt_fin]; simp [c₂, vA])
          exact hne1 hlb.2.2
        · have hlt3 : j.val + 3 < n := by have := hrb.2.1; dsimp [j2] at this; omega
          have he3 : ColEmpty c₁ ((j : ℤ) + 3) := by
            have := colEmpty_of_ext_rev hextA hrb.2.2.1
            rwa [show (j2 : ℤ) + 1 = (j : ℤ) + 3 by omega] at this
          exact h3emp ⟨hlt3, he3⟩
      have hc₂_31 : c₂ (flipRow hf₁ 3, j1) = none := by
        rw [← colAt_fin c₂, colAt_update]; split_ifs with h'
        · have := (flipRow_inj hf₁).mp h'.1; simp at this
        · exact hj1_v ▸ hemp1 _
      have hc₂_22 : c₂ (flipRow hf₁ 2, j2) = none := by
        dsimp only [c₂]
        rw [Function.update_of_ne (fun h' ↦ by
          have := congrArg Fin.val (congrArg Prod.snd h'); dsimp [vA, j1, j2] at this; omega),
          ← colAt_fin c₁]
        exact hanti.2.2.1
      have hs22 : IsSafeVertex c₂ (flipRow hf₁ 2, j2) :=
        isSafeVertex_of_flip_vert_two (colAt_mono hextA hanti.2.1) (colAt_mono hextA hanti.2.2.2)
      refine safeBorders_merge_one_patient h hB hA hnoSound hin hnb_j1
        (rp := flipRow hf₁ 2) (d₁ := (flipRow hf₁ 3, j1)) (d₂ := (flipRow hf₁ 2, j2))
        ?_ (fun heq ↦ by
          have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp [j1, j2] at this; omega)
        (boxProd_adj_left.mpr (case1_adj_flipRow_23 hf₁))
        (boxProd_adj_horiz_step _ (Or.inl (by dsimp [vA, j1, j2]; omega)))
        hc₂_31 hc₂_22 (isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inr rfl)) hs22
        (Or.inl rfl) (Or.inr hnb_j2)
      intro r hr
      rw [← flipRow_flipRow hf₁ r] at hr ⊢
      rcases fin4_eq_cases (flipRow hf₁ r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
      · exact isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inl rfl)
      · exact isSafeVertex_of_isSome (by simp [vA])
      · exact False.elim (hr rfl)
      · exact isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inr rfl)
  · -- Case 1α1: color `(flipRow hf₁ 1, j + 1)` with `a₁`, making all of column `j + 1` safe.
    let vA : Fin 4 × Fin n := (flipRow hf₁ 1, j1)
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA a₁ := by
      rw [isLegalColorMove_grid_flip_iff hf₁ true]
      simp only [stepDir_true, show (j1 : ℤ) - 1 = (j : ℤ) by omega,
        show (j1 : ℤ) + 1 = (j2 : ℤ) by omega]
      exact ⟨hj1_v ▸ hemp1 _, fun r' _ ↦ by rw [hj1_v, hemp1 _]; simp, h1j_ne_a1, h1j2_a1⟩
    let c₂ := Function.update c₁ vA (some a₁)
    have hextA : ∀ u x, c₁ u = some x → c₂ u = some x := ext_of_move hA
    have hnb_j1 : ¬ IsLeftBorder c₂ j1 ∧ ¬ IsRightBorder c₂ j1 :=
      not_border_of_flanked
        (by rw [show (j1 : ℤ) - 1 = (j : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA h0j))
        (by rw [show (j1 : ℤ) + 1 = (j2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some (colAt_mono hextA (hj2_v.symm ▸ h0j2)))
    refine safeBorders_assemble h hB hA hnoSound hin (fun _ ↦ none) []
      (validDoctorMap_empty c₂) (fun _ hs ↦ by simp at hs) (by simp) ?_
      (fun _ _ _ _ _ ⟨_, _, _, hq, _⟩ ↦ by cases hq)
      (fun hrb ↦ False.elim (hnb_j1.2 hrb)) (fun hlb ↦ False.elim (hnb_j1.1 hlb))
      (fun hlb ↦ False.elim (hnb_j1.1 hlb))
    intro r
    rw [← flipRow_flipRow hf₁ r]
    rcases fin4_eq_cases (flipRow hf₁ r) with h' | h' | h' | h' <;> rw [h']
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inl rfl))
    · exact Or.inl (isSafeVertex_of_isSome (by simp [vA]))
    · exact Or.inl (isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 1) (s := -1) (a := a₁)
        (by rw [pathGraph_adj]; decide) (Or.inr rfl)
        (by rw [colAt_fin]; simp [vA])
        (by rw [show (j1 : ℤ) + -1 = (j : ℤ) by omega]; exact colAt_mono hextA h2j))
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf₁ j1 (Or.inr rfl))

end SafeBorderCases

/-! ### 3. Border Existence and Case 1-Safe Border Dispatcher -/

section SafeBorderDispatch

/-- If every interior block vertex of `c₁` is colored and some vertex of `c₁` is uncolored, then
`c₁` possesses at least one border `(j, isRight)`. -/
private lemma exists_border_of_allInt_uncol {n : ℕ} {c₁ : Fin 4 × Fin n → Option (Fin 4)}
    {j₀ : Fin n} (h0 : InBlock c₁ j₀)
    (hallInt : ∀ v : Fin 4 × Fin n, InBlock c₁ v.2 →
      ¬ IsLeftBorder c₁ v.2 → ¬ IsRightBorder c₁ v.2 → (c₁ v).isSome)
    (huncol : ∃ u : Fin 4 × Fin n, c₁ u = none) :
    ∃ (j : Fin n) (isRight : Bool), IsBorderInDir c₁ j isRight := by
  by_contra hnone
  have hnl : ∀ j : Fin n, ¬ IsLeftBorder c₁ j := fun j hlb ↦ hnone ⟨j, false, hlb⟩
  have hnr : ∀ j : Fin n, ¬ IsRightBorder c₁ j := fun j hrb ↦ hnone ⟨j, true, hrb⟩
  have hstep_l : ∀ j : Fin n, InBlock c₁ j → ∀ hpos : 0 < j.val,
      InBlock c₁ ⟨j.val - 1, by omega⟩ := by
    intro j hbj hpos
    by_contra hnb
    have hemp : ColEmpty c₁ ((j : ℤ) - 1) := by
      by_contra hne
      exact hnb (Or.inl (by rwa [show ((⟨j.val - 1, by omega⟩ : Fin n) : ℤ) = (j : ℤ) - 1 by
        dsimp; omega]))
    exact hnl j ⟨hbj, hpos, hemp⟩
  have hstep_r : ∀ j : Fin n, InBlock c₁ j → ∀ hlt : j.val + 1 < n,
      InBlock c₁ ⟨j.val + 1, hlt⟩ := by
    intro j hbj hlt
    by_contra hnb
    have hemp : ColEmpty c₁ ((j : ℤ) + 1) := by
      by_contra hne
      exact hnb (Or.inl (by rwa [show ((⟨j.val + 1, hlt⟩ : Fin n) : ℤ) = (j : ℤ) + 1 by
        simp [Nat.cast_add]]))
    by_cases hlt2 : j.val + 2 < n
    · by_cases hl : 0 < j.val ∧ ColEmpty c₁ ((j : ℤ) - 1)
      · exact hnl j ⟨hbj, hl.1, hl.2⟩
      · exact hnr j ⟨hbj, hlt2, hemp, hl⟩
    · let jNext : Fin n := ⟨j.val + 1, hlt⟩
      have hlast : jNext.val + 1 = n := by dsimp [jNext]; omega
      have hne_j : ¬ ColEmpty c₁ ((jNext : ℤ) - 1) := by
        rw [show (jNext : ℤ) - 1 = (j : ℤ) by dsimp [jNext]; omega]
        exact hbj.elim id fun ⟨hlast', _, _⟩ ↦ by omega
      exact hnb (Or.inr ⟨hlast, by omega, hne_j⟩)
  have hall_in : ∀ k : ℕ, (hk : k < n) → InBlock c₁ ⟨k, hk⟩ := by
    have hdown : ∀ d : ℕ, d ≤ j₀.val → InBlock c₁ ⟨j₀.val - d, by omega⟩ := by
      intro d; induction d with
      | zero => intro _; simpa using h0
      | succ d ih =>
        intro hd
        have hlt_d : j₀.val - d < n := by omega
        have hprev := ih (by omega)
        have hpos : 0 < (⟨j₀.val - d, hlt_d⟩ : Fin n).val := by dsimp; omega
        have hst := hstep_l ⟨j₀.val - d, hlt_d⟩ hprev hpos
        have heq : (⟨(⟨j₀.val - d, hlt_d⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) =
            ⟨j₀.val - (d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq] at hst
    have hn : 0 < n := Nat.zero_lt_of_lt j₀.isLt
    have hzero : InBlock c₁ ⟨0, hn⟩ := by
      have h := hdown j₀.val le_rfl
      have heq : (⟨j₀.val - j₀.val, by omega⟩ : Fin n) = ⟨0, hn⟩ :=
        Fin.ext (Nat.sub_self j₀.val)
      rwa [heq] at h
    intro k; induction k with
    | zero => intro _; exact hzero
    | succ k ih =>
      intro hk
      exact hstep_r ⟨k, by omega⟩ (ih (by omega)) hk
  obtain ⟨⟨ru, ju⟩, hu⟩ := huncol
  have hsome := hallInt (ru, ju) (hall_in ju.val ju.isLt) (hnl ju) (hnr ju)
  rw [hu] at hsome; simp at hsome

/-- **Case 1-safe border dispatcher**: handles all border subcases ($1\delta$, $1\pi$,
$1\alpha\beta F$, $1\beta$, $1\alpha 1\text{--}3$) when `specials = []`, no sound vertices survive
Bob's interior move, all interior block vertices are colored, and an uncolored vertex remains. -/
theorem case1_safe_borders {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    (hallInt : ∀ v : Fin 4 × Fin n, InBlock (Function.update c vB (some aB)) v.2 →
      ¬ IsLeftBorder (Function.update c vB (some aB)) v.2 →
      ¬ IsRightBorder (Function.update c vB (some aB)) v.2 →
      (Function.update c vB (some aB) v).isSome)
    (huncol : ∃ u : Fin 4 × Fin n, Function.update c vB (some aB) u = none) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  let c₁ := Function.update c vB (some aB)
  by_cases hδ : ∃ j isR, IsBorderInDir c₁ j isR ∧ IsDeltaBorder c₁ j isR
  · obtain ⟨j, isR, hj, hdelta⟩ := hδ
    exact case1_safe_delta h hB hnoSound hin hj hdelta
  by_cases hπ : ∃ j isR, IsBorderInDir c₁ j isR ∧ IsPiBorder c₁ j isR
  · obtain ⟨j, isR, hj, hpi⟩ := hπ
    exact case1_safe_pi h hB hnoSound hin hj hpi
  by_cases hfree : ∃ j isR, IsBorderInDir c₁ j isR ∧ IsFreeBorder c₁ j isR ∧
      (IsAlphaBorder c₁ (fun _ ↦ none) j ∨ IsBetaBorder c₁ j isR)
  · obtain ⟨j, isR, hj, hfr, hab⟩ := hfree
    exact case1_safe_free_ab h hB hnoSound hin hj hfr hab
  by_cases hβ : ∃ j isR, IsBorderInDir c₁ j isR ∧ IsBetaBorder c₁ j isR
  · obtain ⟨j, isR, hj, hbeta⟩ := hβ
    have hnfree : ¬ IsFreeBorder c₁ j isR := fun hfr ↦ hfree ⟨j, isR, hj, hfr, Or.inr hbeta⟩
    exact case1_safe_beta h hB hnoSound hin hj hnfree hbeta
  -- No δ, π, γ, β, or free border exists: every border is a non-free α-border.
  have halpha_all : ∀ j isR, IsBorderInDir c₁ j isR → IsAlphaBorder c₁ (fun _ ↦ none) j ∧
      ¬ IsFreeBorder c₁ j isR := fun j isR hj ↦ by
    have hbc := border_valid_c1 h hB hnoSound hin hj
    have hal : IsAlphaBorder c₁ (fun _ ↦ none) j := by
      rcases hbc with hal | hbe | ⟨_, _, _, _, _, _, _, _, _, _, hdoc⟩ | hde | hpi
      · exact hal
      · exact False.elim (hβ ⟨j, isR, hj, hbe⟩)
      · rcases hdoc with hd | hd <;> cases hd
      · exact False.elim (hδ ⟨j, isR, hj, hde⟩)
      · exact False.elim (hπ ⟨j, isR, hj, hpi⟩)
    exact ⟨hal, fun hfr ↦ hfree ⟨j, isR, hj, hfr, Or.inl hal⟩⟩
  have hin1 : InBlock c₁ vB.2 := Or.inl (not_colEmpty_of_colAt_eq_some
    (show colAt c₁ vB.1 vB.2 = some aB by rw [colAt_fin]; simp [c₁]))
  obtain ⟨j₀, isR₀, hj₀⟩ := exists_border_of_allInt_uncol hin1 hallInt huncol
  obtain ⟨j, hj2_lt, hemp1, hal_j, hlb_j2⟩ : ∃ (j : Fin n) (hj2 : j.val + 2 < n),
      ColEmpty c₁ ((j : ℤ) + 1) ∧ IsAlphaBorder c₁ (fun _ ↦ none) j ∧
      IsLeftBorder c₁ ⟨j.val + 2, hj2⟩ := by
    obtain ⟨hb1, hb2, hemp, _⟩ := border_next_bounds h hB hin hj₀
    have ⟨hal0, hnf0⟩ := halpha_all j₀ isR₀ hj₀
    have hne2 : ¬ ColEmpty c₁ ((j₀ : ℤ) + 2 * stepDir isR₀) := fun he2 ↦
      hnf0 ⟨hb1.1, hb1.2, hb2.1, hb2.2, hemp, he2⟩
    cases isR₀
    · simp only [stepDir_false, mul_neg, mul_one, ← sub_eq_add_neg] at hb1 hb2 hemp hne2
      let j : Fin n := ⟨j₀.val - 2, by omega⟩
      have hjv : (j : ℤ) = (j₀ : ℤ) - 2 := by dsimp [j]; omega
      have hj2_lt : j.val + 2 < n := by dsimp [j]; omega
      have hj2_eq : (⟨j.val + 2, hj2_lt⟩ : Fin n) = j₀ := Fin.ext (by dsimp [j]; omega)
      have hemp1 : ColEmpty c₁ ((j : ℤ) + 1) := by
        rwa [show (j : ℤ) + 1 = (j₀ : ℤ) - 1 by omega]
      have hne_j : ¬ ColEmpty c₁ j := by rwa [hjv]
      have hal_j : IsAlphaBorder c₁ (fun _ ↦ none) j := by
        by_cases hl : 0 < j.val ∧ ColEmpty c₁ ((j : ℤ) - 1)
        · exact (halpha_all j false ⟨Or.inl hne_j, hl.1, hl.2⟩).1
        · exact (halpha_all j true ⟨Or.inl hne_j, hj2_lt, hemp1, hl⟩).1
      exact ⟨j, hj2_lt, hemp1, hal_j, hj2_eq.symm ▸ hj₀⟩
    · simp only [stepDir_true, mul_one] at hb1 hb2 hemp hne2
      have hj2_lt : j₀.val + 2 < n := by omega
      let j2 : Fin n := ⟨j₀.val + 2, hj2_lt⟩
      have hlb2 : IsLeftBorder c₁ j2 :=
        ⟨Or.inl (by rwa [show (j2 : ℤ) = (j₀ : ℤ) + 2 by simp [j2, Nat.cast_add]]),
          by dsimp [j2]; omega,
          by rwa [show (j2 : ℤ) - 1 = (j₀ : ℤ) + 1 by simp [j2, Nat.cast_add]; omega]⟩
      exact ⟨j₀, hj2_lt, hemp, hal0, hlb2⟩
  have hprop5_j2 : ∃ (hf₂ : Bool) (a₂ : Fin 4),
      colAt c₁ (flipRow hf₂ 0) ((j : ℤ) + 2) = some a₂ ∧
      colAt c₁ (flipRow hf₂ 2) ((j : ℤ) + 2) = some a₂ ∧
      colAt c₁ (flipRow hf₂ 1) ((j : ℤ) + 2) = none ∧
      colAt c₁ (flipRow hf₂ 3) ((j : ℤ) + 2) = none := by
    have hj2_v : ((⟨j.val + 2, hj2_lt⟩ : Fin n) : ℤ) = (j : ℤ) + 2 := by simp [Nat.cast_add]
    rcases leftBorder_prop5_c1 h hB hnoSound hin hlb_j2 with hbe | hde | hpi | h2u
    · exact False.elim (hβ ⟨⟨j.val + 2, hj2_lt⟩, false, hlb_j2, hbe⟩)
    · exact False.elim (hδ ⟨⟨j.val + 2, hj2_lt⟩, false, hlb_j2, hde⟩)
    · exact False.elim (hπ ⟨⟨j.val + 2, hj2_lt⟩, false, hlb_j2, hpi⟩)
    · rcases h2u with ⟨hf₂, a₂, h0, h2, h1, h3⟩
      rw [hj2_v] at h0 h2 h1 h3
      exact ⟨hf₂, a₂, h0, h2, h1, h3⟩
  exact case1_safe_alpha h hB hnoSound hin hj2_lt hemp1 hal_j hprop5_j2

end SafeBorderDispatch
end Papers.arxiv_2412_17668
