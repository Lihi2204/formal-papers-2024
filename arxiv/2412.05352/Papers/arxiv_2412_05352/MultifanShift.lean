module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v1, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable

/-!
# Precoloring-Preserving Multifans, Fan Shifts, and Claims 1–2

This module formalizes under standard Lean axioms the partial-extension multifan machinery,
linear-sequence shifting, and the two structural claims (`\label{claim1}` and `\label{claim2}`)
inside the proof of Lemma 2.6 (`\label{lem2.2}`) of Gao, Shan, and Wang (`arXiv:2412.05352v1`).

## Main declarations

- `Papers.«arxiv-2412.05352».IsProperExt`, `Papers.«arxiv-2412.05352».IsFree`,
  `Papers.«arxiv-2412.05352».IsLinearFanOut`, `Papers.«arxiv-2412.05352».IsMultifanOut`,
  `Papers.«arxiv-2412.05352».coloredCount`, `Papers.«arxiv-2412.05352».IsMaxExt`.
- `Papers.«arxiv-2412.05352».exists_max_isMultifanOut`: existence of a maximum-length
  `E_Q`-avoiding multifan starting from an uncolored edge `e₀ ∉ E_Q`.
- `Papers.«arxiv-2412.05352».claim1_not_both_free`: Claim 1 (`\label{claim1}`).
- `Papers.«arxiv-2412.05352».claim2_card_filter_free_le`: Claim 2 (`\label{claim2}`).

## Source correspondence

- `arxiv.tex`, Section 2, `\label{claim1}` and `\label{claim2}`
  inside the proof of `\label{lem2.2}`.
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set
open scoped Graph

section MultifanClaims

variable {α β κ : Type*}

/-- A partial edge coloring `φ : E(G) → Option κ` is a **proper extension** of a precoloring
`c₀ : E_Q → κ` if no two distinct incident edges share the same assigned color and `φ` agrees with
`c₀` on `E_Q`. -/
def IsProperExt (G : Graph α β) (E_Q : Finset E(G)) (c₀ : E_Q → κ) (φ : E(G) → Option κ) : Prop :=
  (∀ e₁ e₂ : E(G), ∀ x : α, ∀ a : κ,
    G.Inc e₁.1 x → G.Inc e₂.1 x → φ e₁ = some a → φ e₂ = some a → e₁ = e₂) ∧
  ∀ e : E_Q, φ e.1 = some (c₀ e)

lemma isProperExt_def (G : Graph α β) (E_Q : Finset E(G)) (c₀ : E_Q → κ)
    (φ : E(G) → Option κ) :
    IsProperExt G E_Q c₀ φ =
      ((∀ e₁ e₂ : E(G), ∀ x : α, ∀ a : κ,
          G.Inc e₁.1 x → G.Inc e₂.1 x → φ e₁ = some a → φ e₂ = some a → e₁ = e₂) ∧
        ∀ e : E_Q, φ e.1 = some (c₀ e)) := (rfl)

@[simp, grind =]
theorem isProperExt_iff {G : Graph α β} {E_Q : Finset E(G)} {c₀ : E_Q → κ}
    {φ : E(G) → Option κ} :
    IsProperExt G E_Q c₀ φ ↔
      (∀ e₁ e₂ : E(G), ∀ x : α, ∀ a : κ,
          G.Inc e₁.1 x → G.Inc e₂.1 x → φ e₁ = some a → φ e₂ = some a → e₁ = e₂) ∧
        ∀ e : E_Q, φ e.1 = some (c₀ e) := Iff.rfl

/-- Color `a` is **free** (missing) at vertex `v` under partial edge coloring `φ` if no edge
incident to `v` receives `some a`. -/
def IsFree (G : Graph α β) (φ : E(G) → Option κ) (v : α) (a : κ) : Prop :=
  ∀ e : E(G), G.Inc e.1 v → φ e ≠ some a

lemma isFree_def (G : Graph α β) (φ : E(G) → Option κ) (v : α) (a : κ) :
    IsFree G φ v a = ∀ e : E(G), G.Inc e.1 v → φ e ≠ some a := (rfl)

@[simp, grind =]
theorem isFree_iff {G : Graph α β} {φ : E(G) → Option κ} {v : α} {a : κ} :
    IsFree G φ v a ↔ ∀ e : E(G), G.Inc e.1 v → φ e ≠ some a := Iff.rfl

private lemma isProperExt_update_none {G : Graph α β} [DecidableEq E(G)] {E_Q : Finset E(G)}
    {c₀ : E_Q → κ} {φ : E(G) → Option κ} (hφ : IsProperExt G E_Q c₀ φ) {e₀ : E(G)}
    (he₀ : e₀ ∉ E_Q) : IsProperExt G E_Q c₀ (Function.update φ e₀ none) := by
  refine ⟨fun e₁ e₂ x a h₁ h₂ hc₁ hc₂ ↦ ?_, fun e ↦ ?_⟩
  · by_cases h₁' : e₁ = e₀
    · simp [h₁'] at hc₁
    · by_cases h₂' : e₂ = e₀
      · simp [h₂'] at hc₂
      · exact hφ.1 e₁ e₂ x a h₁ h₂ (by simpa [h₁'] using hc₁) (by simpa [h₂'] using hc₂)
  · simpa [show e.1 ≠ e₀ from fun h ↦ he₀ (h ▸ e.2)] using hφ.2 e

private lemma isProperExt_update_some {G : Graph α β} [DecidableEq E(G)] {E_Q : Finset E(G)}
    {c₀ : E_Q → κ} {φ : E(G) → Option κ} (hφ : IsProperExt G E_Q c₀ φ) {e₀ : E(G)} {x y : α}
    {a : κ} (he₀ : e₀ ∉ E_Q) (hlink : G.IsLink e₀.1 x y)
    (hx : IsFree G φ x a) (hy : IsFree G φ y a) :
    IsProperExt G E_Q c₀ (Function.update φ e₀ (some a)) := by
  refine ⟨fun e₁ e₂ z b h₁ h₂ hc₁ hc₂ ↦ ?_,
    fun e ↦ by simpa [show e.1 ≠ e₀ from fun h ↦ he₀ (h ▸ e.2)] using hφ.2 e⟩
  have hnot {f : E(G)} (hf : f ≠ e₀) (hz : G.Inc e₀.1 z) (hfk : G.Inc f.1 z)
      (hcf : φ f = some a) : False :=
    (hz.eq_or_eq_of_isLink hlink).elim (fun hzx ↦ hx f (hzx ▸ hfk) hcf)
      (fun hzy ↦ hy f (hzy ▸ hfk) hcf)
  by_cases h₁' : e₁ = e₀ <;> by_cases h₂' : e₂ = e₀
  · exact h₁'.trans h₂'.symm
  · rw [h₁', Function.update_self] at hc₁; rw [Function.update_of_ne h₂'] at hc₂
    exact False.elim (hnot h₂' (h₁' ▸ h₁) h₂ (Option.some.inj hc₁ ▸ hc₂))
  · rw [Function.update_of_ne h₁'] at hc₁; rw [h₂', Function.update_self] at hc₂
    exact False.elim (hnot h₁' (h₂' ▸ h₂) h₁ (Option.some.inj hc₂ ▸ hc₁))
  · exact hφ.1 e₁ e₂ z b h₁ h₂ (by simpa [h₁'] using hc₁) (by simpa [h₂'] using hc₂)

private lemma isFree_update_none {G : Graph α β} [DecidableEq E(G)] {φ : E(G) → Option κ}
    {v : α} {a : κ} (hfree : IsFree G φ v a) (e₀ : E(G)) :
    IsFree G (Function.update φ e₀ none) v a := fun e he hcol ↦ by
  by_cases h : e = e₀
  · simp [h] at hcol
  · exact hfree e he (by simpa [h] using hcol)

/-- An `E_Q`-avoiding **linear sequence** centered at `x` with respect to `φ`: distinct neighbors
`L.map Prod.snd`, edges outside `E_Q` linking `x` to those neighbors, uncolored initial edge, and
each subsequent edge colored by a color missing at the immediately preceding neighbor. -/
def IsLinearFanOut (G : Graph α β) (E_Q : Finset E(G)) (φ : E(G) → Option κ)
    (x : α) (L : List (E(G) × α)) : Prop :=
  (L.map Prod.snd).Nodup ∧
  (∀ p ∈ L, p.1 ∉ E_Q ∧ G.IsLink p.1.1 x p.2) ∧
  L ≠ [] ∧
  (∀ h0 : L ≠ [], φ (L[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ a : κ, φ (L[i + 1]'hi).1 = some a ∧ IsFree G φ (L[i]'(Nat.lt_of_succ_lt hi)).2 a

lemma isLinearFanOut_def (G : Graph α β) (E_Q : Finset E(G)) (φ : E(G) → Option κ)
    (x : α) (L : List (E(G) × α)) :
    IsLinearFanOut G E_Q φ x L =
      ((L.map Prod.snd).Nodup ∧
        (∀ p ∈ L, p.1 ∉ E_Q ∧ G.IsLink p.1.1 x p.2) ∧
        L ≠ [] ∧
        (∀ h0 : L ≠ [], φ (L[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length),
          ∃ a : κ, φ (L[i + 1]'hi).1 = some a ∧ IsFree G φ (L[i]'(Nat.lt_of_succ_lt hi)).2 a) :=
  (rfl)

private lemma shiftLinearFanOut {G : Graph α β} [G.Loopless] {E_Q : Finset E(G)} {c₀ : E_Q → κ}
    (x : α) (γ : κ) :
    ∀ (L : List (E(G) × α)) (φ : E(G) → Option κ) (hLne : L ≠ []),
      IsProperExt G E_Q c₀ φ →
      IsLinearFanOut G E_Q φ x L →
      IsFree G φ x γ →
      IsFree G φ (L.getLast hLne).2 γ →
      ∃ φ' : E(G) → Option κ, IsProperExt G E_Q c₀ φ' ∧
        ∀ e : E(G), (φ' e).isSome ↔ e = (L[0]'(List.length_pos_of_ne_nil hLne)).1 ∨ (φ e).isSome
  | [], _, hLne, _, _, _, _ => False.elim (hLne rfl)
  | [(e₀, y₀)], φ, _, hφ, hfan, hxγ, hyγ => by
    classical
    obtain ⟨he₀_out, hlink0⟩ := hfan.2.1 (e₀, y₀) (by simp)
    refine ⟨Function.update φ e₀ (some γ),
      isProperExt_update_some hφ he₀_out hlink0 hxγ hyγ, fun e ↦ ?_⟩
    by_cases he : e = e₀ <;> simp [he]
  | (e₀, y₀) :: (e₁, y₁) :: rest, φ, _, hφ, hfan, hxγ, hyγ => by
    classical
    obtain ⟨hnodup, hlink, _, _, hstep⟩ := hfan
    obtain ⟨a₁, ha₁_col, ha₁_free⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha₁_col ha₁_free
    obtain ⟨he₀_out, hlink0⟩ := hlink (e₀, y₀) (by simp)
    obtain ⟨he₁_out, hlink1⟩ := hlink (e₁, y₁) (by simp)
    have hy₀_notMem : y₀ ∉ ((e₁, y₁) :: rest).map Prod.snd := (List.nodup_cons.1 hnodup).1
    have hy₁_notMem : y₁ ∉ rest.map Prod.snd :=
      (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).1
    have he₁_ne_e₀ : e₁ ≠ e₀ := fun heq ↦
      hy₀_notMem (List.mem_cons.2 (Or.inl (hlink0.right_unique (heq ▸ hlink1))))
    let φ₀ := Function.update φ e₁ none
    have hφ₀ : IsProperExt G E_Q c₀ φ₀ := isProperExt_update_none hφ he₁_out
    have hφ₀_x : IsFree G φ₀ x a₁ := fun e he hcol ↦ by
      by_cases h : e = e₁
      · simp [φ₀, h] at hcol
      · exact h (hφ.1 e e₁ x a₁ he hlink1.inc_left (by simpa [φ₀, h] using hcol) ha₁_col)
    have hφ₀_y₀ : IsFree G φ₀ y₀ a₁ := isFree_update_none ha₁_free e₁
    let φ₁ := Function.update φ₀ e₀ (some a₁)
    have hφ₁ : IsProperExt G E_Q c₀ φ₁ :=
      isProperExt_update_some hφ₀ he₀_out hlink0 hφ₀_x hφ₀_y₀
    have hφ₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ δ, IsFree G φ v δ → IsFree G φ₁ v δ := by
      intro v hvx hvy₀ δ hfree e he hcol
      have hne0 : e ≠ e₀ := fun heq ↦ (he.eq_or_eq_of_isLink (heq ▸ hlink0)).elim hvx hvy₀
      exact isFree_update_none hfree e₁ e he (by simpa [φ₁, hne0] using hcol)
    have hxγ₁ : IsFree G φ₁ x γ := fun e he hcol ↦ by
      by_cases h : e = e₀
      · have hγa₁ : a₁ = γ := Option.some.inj (by simpa [φ₁, h] using hcol)
        exact hxγ e₁ hlink1.inc_left (hγa₁ ▸ ha₁_col)
      · exact isFree_update_none hxγ e₁ e he (by simpa [φ₁, h] using hcol)
    have hfan₁ : IsLinearFanOut G E_Q φ₁ x ((e₁, y₁) :: rest) := by
      refine ⟨(List.nodup_cons.1 hnodup).2, fun p hp ↦ hlink p (by simp [hp]),
        List.cons_ne_nil _ _, fun _ ↦ by simp [φ₁, φ₀, he₁_ne_e₀], fun i hi ↦ ?_⟩
      obtain ⟨a, ha_col, ha_free⟩ := hstep (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at ha_col ha_free
      have hp_mem : rest[i]'(by simpa using hi) ∈ rest := List.getElem_mem _
      have hp_link :
          G.IsLink (rest[i]'(by simpa using hi)).1.1 x (rest[i]'(by simpa using hi)).2 :=
        (hlink _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp_mem))).2
      have he0 : (rest[i]'(by simpa using hi)).1 ≠ e₀ := fun heq ↦ by
        have hy_eq : (rest[i]'(by simpa using hi)).2 = y₀ :=
          (hlink0.right_unique (heq ▸ hp_link)).symm
        exact hy₀_notMem (List.mem_cons_of_mem _ (hy_eq ▸ List.mem_map_of_mem hp_mem))
      have he1 : (rest[i]'(by simpa using hi)).1 ≠ e₁ := fun heq ↦ by
        have hy_eq : (rest[i]'(by simpa using hi)).2 = y₁ :=
          (hlink1.right_unique (heq ▸ hp_link)).symm
        exact hy₁_notMem (hy_eq ▸ List.mem_map_of_mem hp_mem)
      have hmem : ((e₁, y₁) :: rest)[i]'(Nat.lt_of_succ_lt hi) ∈ (e₁, y₁) :: rest :=
        List.getElem_mem _
      have hv_ne_x : (((e₁, y₁) :: rest)[i]'(Nat.lt_of_succ_lt hi)).2 ≠ x :=
        (hlink _ (List.mem_cons_of_mem _ hmem)).2.ne.symm
      have hv_ne_y₀ : (((e₁, y₁) :: rest)[i]'(Nat.lt_of_succ_lt hi)).2 ≠ y₀ := fun h ↦
        hy₀_notMem (h ▸ List.mem_map_of_mem hmem)
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [φ₁, φ₀, he0, he1] using ha_col,
        hφ₁_free_of_ne _ hv_ne_x hv_ne_y₀ a ha_free⟩
    have hlast_mem : ((e₁, y₁) :: rest).getLast (List.cons_ne_nil _ _) ∈ (e₁, y₁) :: rest :=
      List.getLast_mem _
    have hyγ₁ : IsFree G φ₁ (((e₁, y₁) :: rest).getLast (List.cons_ne_nil _ _)).2 γ :=
      hφ₁_free_of_ne _ (hlink _ (List.mem_cons_of_mem _ hlast_mem)).2.ne.symm
        (fun h ↦ hy₀_notMem (h ▸ List.mem_map_of_mem hlast_mem)) γ
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hyγ)
    obtain ⟨φ', hφ', hsupp⟩ :=
      shiftLinearFanOut x γ ((e₁, y₁) :: rest) φ₁ (List.cons_ne_nil _ _) hφ₁ hfan₁ hxγ₁ hyγ₁
    refine ⟨φ', hφ', fun e ↦ ?_⟩
    rw [hsupp e]; simp only [List.getElem_cons_zero]
    by_cases he0 : e = e₀
    · simp [he0, φ₁]
    · by_cases he1 : e = e₁
      · simp [he1, ha₁_col]
      · simp [φ₁, φ₀, he0, he1]

/-- An `E_Q`-avoiding **multifan** centered at `x` with respect to `φ`: distinct neighbors
`F.map Prod.snd`, edges outside `E_Q` linking `x` to those neighbors, uncolored initial edge, and
each subsequent edge `F[i].1` colored by a color missing at some earlier neighbor `F[p].2`
(`p < i`). -/
def IsMultifanOut (G : Graph α β) (E_Q : Finset E(G)) (φ : E(G) → Option κ)
    (x : α) (F : List (E(G) × α)) : Prop :=
  (F.map Prod.snd).Nodup ∧
  (∀ p ∈ F, p.1 ∉ E_Q ∧ G.IsLink p.1.1 x p.2) ∧
  F ≠ [] ∧
  (∀ h0 : F ≠ [], φ (F[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
  ∀ (i : ℕ) (hi : i < F.length), i ≠ 0 →
    ∃ p, ∃ hp : p < i, ∃ a : κ,
      φ (F[i]'hi).1 = some a ∧ IsFree G φ (F[p]'(lt_trans hp hi)).2 a

lemma isMultifanOut_def (G : Graph α β) (E_Q : Finset E(G)) (φ : E(G) → Option κ)
    (x : α) (F : List (E(G) × α)) :
    IsMultifanOut G E_Q φ x F =
      ((F.map Prod.snd).Nodup ∧
        (∀ p ∈ F, p.1 ∉ E_Q ∧ G.IsLink p.1.1 x p.2) ∧
        F ≠ [] ∧
        (∀ h0 : F ≠ [], φ (F[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
        ∀ (i : ℕ) (hi : i < F.length), i ≠ 0 →
          ∃ p, ∃ hp : p < i, ∃ a : κ,
            φ (F[i]'hi).1 = some a ∧ IsFree G φ (F[p]'(lt_trans hp hi)).2 a) := (rfl)

@[simp, grind =]
theorem isMultifanOut_iff {G : Graph α β} {E_Q : Finset E(G)} {φ : E(G) → Option κ}
    {x : α} {F : List (E(G) × α)} :
    IsMultifanOut G E_Q φ x F ↔
      (F.map Prod.snd).Nodup ∧
        (∀ p ∈ F, p.1 ∉ E_Q ∧ G.IsLink p.1.1 x p.2) ∧
        F ≠ [] ∧
        (∀ h0 : F ≠ [], φ (F[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
        ∀ (i : ℕ) (hi : i < F.length), i ≠ 0 →
          ∃ p, ∃ hp : p < i, ∃ a : κ,
            φ (F[i]'hi).1 = some a ∧ IsFree G φ (F[p]'(lt_trans hp hi)).2 a := Iff.rfl

private lemma exists_isLinearFanOut_of_isMultifanOut {G : Graph α β} {E_Q : Finset E(G)}
    {φ : E(G) → Option κ} {x : α} {F : List (E(G) × α)} (hF : IsMultifanOut G E_Q φ x F) :
    ∀ (m : ℕ) (hm : m < F.length),
      ∃ (L : List (E(G) × α)) (hL : IsLinearFanOut G E_Q φ x L),
        L[0]'(List.length_pos_of_ne_nil hL.2.2.1) = F[0]'(List.length_pos_of_ne_nil hF.2.2.1) ∧
        L.getLast hL.2.2.1 = F[m]'hm ∧
        ∀ q ∈ L, ∃ k ≤ m, ∃ hk : k < F.length, q = F[k]'hk := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨[F[0]'hm], ⟨List.nodup_singleton _, fun q hq ↦ ?_, List.cons_ne_nil _ _,
        fun _ ↦ hF.2.2.2.1 hF.2.2.1, fun i hi ↦ by simp at hi⟩, rfl, rfl, fun q hq ↦ ?_⟩
      · rw [List.mem_singleton.1 hq]; exact hF.2.1 _ (List.getElem_mem _)
      · exact ⟨0, le_rfl, hm, List.mem_singleton.1 hq⟩
    · obtain ⟨p, hpm, a, ha_col, ha_free⟩ := hF.2.2.2.2 m hm hm0
      obtain ⟨L, hL, hL0, hLlast, hLsub⟩ := ih p hpm (lt_trans hpm hm)
      have hLne : L ≠ [] := hL.2.2.1
      have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
      have hnotMem : (F[m]'hm).2 ∉ L.map Prod.snd := by
        intro hmem
        obtain ⟨q, hqL, hqeq⟩ := List.mem_map.1 hmem
        obtain ⟨k, hkp, hkF, rfl⟩ := hLsub q hqL
        have hkm : k = m := (List.Nodup.getElem_inj_iff hF.1
          (i := k) (hi := by simpa using hkF) (j := m) (hj := by simpa using hm)).1
          (by simpa using hqeq)
        omega
      let L' := L ++ [F[m]'hm]
      have hL'ne : L' ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _)
      have hL'fan : IsLinearFanOut G E_Q φ x L' := by
        refine ⟨?_, fun q hq ↦ ?_, hL'ne,
          fun _ ↦ by simpa [L', List.getElem_append_left hLpos] using hL.2.2.2.1 hLne,
          fun i hi ↦ ?_⟩
        · rw [List.map_append, List.map_singleton]
          refine List.nodup_append.2 ⟨hL.1, List.nodup_singleton _, fun v hv w hw hvw ↦ ?_⟩
          subst hvw; rw [List.mem_singleton.1 hw] at hv; exact hnotMem hv
        · exact (List.mem_append.1 hq).elim (hL.2.1 q)
            fun hq' ↦ List.mem_singleton.1 hq' ▸ hF.2.1 _ (List.getElem_mem _)
        · rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < L.length
          · simpa [L', List.getElem_append_left hil,
              List.getElem_append_left (Nat.lt_of_succ_lt hil)] using hL.2.2.2.2 i hil
          · have hi_eq : i + 1 = L.length := by omega
            have hi_lt : i < L.length := by omega
            have hlast : L[i]'hi_lt = L.getLast hLne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            exact ⟨a, by simp [L', hi_eq, ha_col],
              by simpa [L', List.getElem_append_left hi_lt, hlast, hLlast] using ha_free⟩
      refine ⟨L', hL'fan, by simpa [L', List.getElem_append_left hLpos] using hL0,
        by simp [L'], fun q hq ↦ (List.mem_append.1 hq).elim
          (fun hqL ↦ let ⟨k, hkp, hkF, hqk⟩ := hLsub q hqL
            ⟨k, le_trans hkp (Nat.le_of_lt hpm), hkF, hqk⟩)
          fun hqm ↦ ⟨m, le_rfl, hm, List.mem_singleton.1 hqm⟩⟩

/-- Every `E_Q`-avoiding multifan is nonempty. -/
theorem IsMultifanOut.ne_nil {G : Graph α β} {E_Q : Finset E(G)} {φ : E(G) → Option κ}
    {x : α} {F : List (E(G) × α)} (hF : IsMultifanOut G E_Q φ x F) : F ≠ [] := hF.2.2.1

/-- Existence of a maximum-length `E_Q`-avoiding multifan centered at `x` starting from an
uncolored edge `e₀ ∉ E_Q` linking `x` and `y₀`. -/
theorem exists_max_isMultifanOut {G : Graph α β} [Finite E(G)] {E_Q : Finset E(G)}
    {φ : E(G) → Option κ} {e₀ : E(G)} {x y₀ : α} (he₀_out : e₀ ∉ E_Q)
    (hlink : G.IsLink e₀.1 x y₀) (hnone : φ e₀ = none) :
    ∃ (F : List (E(G) × α)) (hF : IsMultifanOut G E_Q φ x F),
      F[0]'(List.length_pos_of_ne_nil hF.ne_nil) = (e₀, y₀) ∧
      ∀ (F' : List (E(G) × α)) (hF' : IsMultifanOut G E_Q φ x F'),
        F'[0]'(List.length_pos_of_ne_nil hF'.ne_nil) = (e₀, y₀) → F'.length ≤ F.length := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let P : ℕ → Prop := fun n ↦
    ∃ (F : List (E(G) × α)) (hF : IsMultifanOut G E_Q φ x F),
      F.length = n ∧ F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = (e₀, y₀)
  have hP1 : P 1 :=
    ⟨[(e₀, y₀)], ⟨List.nodup_singleton _,
      fun p hp ↦ by simpa [List.mem_singleton.1 hp] using And.intro he₀_out hlink,
      List.cons_ne_nil _ _, fun _ ↦ hnone, fun i hi hi0 ↦ by simp at hi; omega⟩, rfl, rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card E(G) + 1)).filter P
  have h1_lt : 1 < Fintype.card E(G) + 1 := Nat.succ_lt_succ (Fintype.card_pos_iff.2 ⟨e₀⟩)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1_lt, hP1⟩⟩
  obtain ⟨F, hF, hFlen, hF0⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
  refine ⟨F, hF, hF0, fun F' hF' hF'0 ↦ ?_⟩
  have hlen_le : F'.length ≤ Fintype.card E(G) := by
    have hinj : Function.Injective (fun i : Fin F'.length ↦ (F'[i]).1) := by
      intro i j hij
      have hy : (F'[i]).2 = (F'[j]).2 :=
        (hF'.2.1 _ (List.getElem_mem _)).2.right_unique
          (congrArg Subtype.val hij ▸ (hF'.2.1 _ (List.getElem_mem _)).2)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hF'.1
        (i := i.1) (hi := by simp) (j := j.1) (hj := by simp)).1 (by simpa using hy))
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  rw [hFlen]
  exact Finset.le_max' S F'.length
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hlen_le), F', hF', rfl, hF'0⟩)

/-- Number of colored edges of `G` under partial coloring `φ`. -/
def coloredCount (G : Graph α β) [Fintype E(G)] (φ : E(G) → Option κ) : ℕ :=
  (Finset.univ.filter fun e : E(G) ↦ (φ e).isSome).card

lemma coloredCount_def (G : Graph α β) [Fintype E(G)] (φ : E(G) → Option κ) :
    coloredCount G φ = (Finset.univ.filter fun e : E(G) ↦ (φ e).isSome).card := (rfl)

/-- `φ` is a **maximum-cardinality proper extension** of `c₀ : E_Q → κ` if `φ` is a proper
extension and no proper extension `ψ` colors strictly more edges. -/
def IsMaxExt (G : Graph α β) [Fintype E(G)] (E_Q : Finset E(G)) (c₀ : E_Q → κ)
    (φ : E(G) → Option κ) : Prop :=
  IsProperExt G E_Q c₀ φ ∧ ∀ ψ, IsProperExt G E_Q c₀ ψ → coloredCount G ψ ≤ coloredCount G φ

lemma isMaxExt_def (G : Graph α β) [Fintype E(G)] (E_Q : Finset E(G)) (c₀ : E_Q → κ)
    (φ : E(G) → Option κ) :
    IsMaxExt G E_Q c₀ φ =
      (IsProperExt G E_Q c₀ φ ∧
        ∀ ψ, IsProperExt G E_Q c₀ ψ → coloredCount G ψ ≤ coloredCount G φ) :=
  (rfl)

@[simp, grind =]
theorem isMaxExt_iff {G : Graph α β} {_ : Fintype E(G)} {E_Q : Finset E(G)} {c₀ : E_Q → κ}
    {φ : E(G) → Option κ} :
    IsMaxExt G E_Q c₀ φ ↔
      IsProperExt G E_Q c₀ φ ∧
        ∀ ψ, IsProperExt G E_Q c₀ ψ → coloredCount G ψ ≤ coloredCount G φ :=
  Iff.rfl

/-- Under any maximum-cardinality proper extension `ψ` of `c₀`, no color `γ` can be simultaneously
missing at the center `u` and at a neighbor `F[i].2` of any `E_Q`-avoiding multifan `F` at `u`. -/
theorem claim1_not_both_free (G : Graph α β) [G.Loopless] [Fintype E(G)]
    {E_Q : Finset E(G)} {c₀ : E_Q → κ} {ψ : E(G) → Option κ}
    (hmax : IsMaxExt G E_Q c₀ ψ) {u : α} {F : List (E(G) × α)}
    (hF : IsMultifanOut G E_Q ψ u F) (i : Fin F.length) (γ : κ) :
    ¬ (IsFree G ψ u γ ∧ IsFree G ψ F[i].2 γ) := by
  classical
  rintro ⟨huγ, hiγ⟩
  obtain ⟨L, hL, hL0, hLlast, _⟩ := exists_isLinearFanOut_of_isMultifanOut hF i.1 i.2
  obtain ⟨ψ', hψ', hsupp⟩ := shiftLinearFanOut u γ L ψ hL.2.2.1 hmax.1 hL huγ
    (by simpa [hLlast] using hiγ)
  let e₀ := (F[0]'(List.length_pos_of_ne_nil hF.2.2.1)).1
  have he₀_notMem : e₀ ∉ Finset.univ.filter (fun e : E(G) ↦ (ψ e).isSome) := by
    simp [hF.2.2.2.1 hF.2.2.1, e₀]
  have hfilt : Finset.univ.filter (fun e : E(G) ↦ (ψ' e).isSome) =
      insert e₀ (Finset.univ.filter fun e : E(G) ↦ (ψ e).isSome) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    simpa [hL0, e₀] using hsupp e
  have hcnt : coloredCount G ψ' = coloredCount G ψ + 1 := by
    dsimp [coloredCount]; rw [hfilt, Finset.card_insert_of_notMem he₀_notMem]
  have := hmax.2 ψ' hψ'; omega

private def extKempeGraph (G : Graph α β) (φ : E(G) → Option κ) (α_col γ_col : κ) :
    SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ e : E(G), G.IsLink e.1 u v ∧ (φ e = some α_col ∨ φ e = some γ_col)
  symm := ⟨fun _ _ ⟨hne, e, he, hcol⟩ ↦ ⟨hne.symm, e, he.symm, hcol⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma extKempeGraph_deg_le_two {G : Graph α β} {E_Q : Finset E(G)} {c₀ : E_Q → κ}
    {φ : E(G) → Option κ} (hφ : IsProperExt G E_Q c₀ φ) (α_col γ_col : κ) (z w₁ w₂ w₃ : α)
    (h₁ : (extKempeGraph G φ α_col γ_col).Adj z w₁)
    (h₂ : (extKempeGraph G φ α_col γ_col).Adj z w₂)
    (h₃ : (extKempeGraph G φ α_col γ_col).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁; obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂; obtain ⟨_, e₃, hl₃, hc₃⟩ := h₃
  have eq_end {f₁ f₂ : E(G)} {v₁ v₂ : α} {a : κ} (hf₁ : G.IsLink f₁.1 z v₁)
      (hf₂ : G.IsLink f₂.1 z v₂) (hcf₁ : φ f₁ = some a) (hcf₂ : φ f₂ = some a) : v₁ = v₂ :=
    hf₁.right_unique (congrArg Subtype.val
      (hφ.1 f₁ f₂ z a hf₁.inc_left hf₂.inc_left hcf₁ hcf₂) ▸ hf₂)
  rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂ <;> rcases hc₃ with hc₃ | hc₃ <;>
    first
    | exact Or.inl (eq_end hl₁ hl₂ hc₁ hc₂)
    | exact Or.inr (Or.inl (eq_end hl₁ hl₃ hc₁ hc₃))
    | exact Or.inr (Or.inr (eq_end hl₂ hl₃ hc₂ hc₃))

private lemma extKempeGraph_deg_le_one_left {G : Graph α β} {E_Q : Finset E(G)} {c₀ : E_Q → κ}
    {φ : E(G) → Option κ} (hφ : IsProperExt G E_Q c₀ φ) {α_col γ_col : κ} {v : α}
    (hv : IsFree G φ v α_col) {w₁ w₂ : α}
    (h₁ : (extKempeGraph G φ α_col γ_col).Adj v w₁)
    (h₂ : (extKempeGraph G φ α_col γ_col).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁; obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  exact hl₁.right_unique (congrArg Subtype.val (hφ.1 e₁ e₂ v γ_col hl₁.inc_left hl₂.inc_left
    (hc₁.resolve_left (hv e₁ hl₁.inc_left)) (hc₂.resolve_left (hv e₂ hl₂.inc_left))) ▸ hl₂)

private lemma extKempeGraph_deg_le_one_right {G : Graph α β} {E_Q : Finset E(G)} {c₀ : E_Q → κ}
    {φ : E(G) → Option κ} (hφ : IsProperExt G E_Q c₀ φ) {α_col γ_col : κ} {v : α}
    (hv : IsFree G φ v γ_col) {w₁ w₂ : α}
    (h₁ : (extKempeGraph G φ α_col γ_col).Adj v w₁)
    (h₂ : (extKempeGraph G φ α_col γ_col).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁; obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  exact hl₁.right_unique (congrArg Subtype.val (hφ.1 e₁ e₂ v α_col hl₁.inc_left hl₂.inc_left
    (hc₁.resolve_right (hv e₁ hl₁.inc_left)) (hc₂.resolve_right (hv e₂ hl₂.inc_left))) ▸ hl₂)

private lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : α}
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : α} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq =>
    False.elim (hrq (by rw [SimpleGraph.Walk.support_cons]; exact
      List.mem_cons_of_mem u (ha v r h₂ hr ▸ q'.start_mem_support)))
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ =>
    False.elim (hrp (by rw [SimpleGraph.Walk.support_cons]; exact
      List.mem_cons_of_mem u (hb v r h₁ hr ▸ p'.start_mem_support)))
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦ hrp <| by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support)
    have hv₂r : r ≠ v₂ := fun h ↦ hrq <| by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support)
    have hv : v₁ = v₂ := (hdeg2 u r v₁ v₂ hr h₁ h₂).elim (fun h ↦ False.elim (hv₁r h))
      fun h ↦ h.elim (fun h ↦ False.elim (hv₂r h)) id
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1

private lemma not_reachable_both_of_deg_le_two {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : α} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, H.Adj x w₁ → H.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ¬ H.Reachable x a ∨ ¬ H.Reachable x b := by
  by_contra h; push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath; obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv := hx _ _ h₁ h₂; subst hv
      exact hab (eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1)

private lemma card_filter_reachable_le_two {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {T : Finset α} (hT1 : ∀ z ∈ T, ∀ w₁ w₂, H.Adj z w₁ → H.Adj z w₂ → w₁ = w₂)
    (s : α) [DecidablePred (H.Reachable s)] :
    (T.filter fun z ↦ H.Reachable s z).card ≤ 2 := by
  classical
  by_contra hlt
  obtain ⟨x, hx, a, ha, b, hb, hxa, hxb, hab⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_ge hlt)
  obtain ⟨hxT, hsx⟩ := Finset.mem_filter.mp hx; obtain ⟨haT, hsa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hsb⟩ := Finset.mem_filter.mp hb
  exact (not_reachable_both_of_deg_le_two hdeg2 hxa hxb hab
    (hT1 x hxT) (hT1 a haT) (hT1 b hbT)).elim (· (hsx.symm.trans hsa)) (· (hsx.symm.trans hsb))

private noncomputable def swapExtKempe [DecidableEq κ] (G : Graph α β) (φ : E(G) → Option κ)
    (α_col γ_col : κ) (s : α) (e : E(G)) : Option κ := by
  classical
  exact if ∃ z, G.Inc e.1 z ∧ (extKempeGraph G φ α_col γ_col).Reachable s z then
    (φ e).map (Equiv.swap α_col γ_col)
  else φ e

private lemma swapExtKempe_apply_of_inc [DecidableEq κ] {G : Graph α β} {φ : E(G) → Option κ}
    (α_col γ_col : κ) (s v : α) {e : E(G)} (hev : G.Inc e.1 v) :
    swapExtKempe G φ α_col γ_col s e =
      (φ e).map (by classical exact if (extKempeGraph G φ α_col γ_col).Reachable s v then
        (Equiv.swap α_col γ_col : κ → κ) else id) := by
  classical
  unfold swapExtKempe
  by_cases hrv : (extKempeGraph G φ α_col γ_col).Reachable s v
  · have hex : ∃ z, G.Inc e.1 z ∧ (extKempeGraph G φ α_col γ_col).Reachable s z := ⟨v, hev, hrv⟩
    simp [hrv, hex]
  · simp only [hrv, ↓reduceIte, Option.map_id]
    split_ifs with hex
    · cases hce : φ e with
      | none => rfl
      | some η =>
        by_cases hη : η = α_col ∨ η = γ_col
        · exfalso
          obtain ⟨u, heu, hru⟩ := hex
          have huv : u ≠ v := fun h ↦ hrv (h ▸ hru)
          obtain ⟨w, hlw⟩ := hev
          have huw : u = w := heu.eq_of_isLink_of_ne_left hlw huv
          have hlink : G.IsLink e.1 u v := (huw ▸ hlw).symm
          have hadj : (extKempeGraph G φ α_col γ_col).Adj u v :=
            ⟨huv, e, hlink, hη.elim (fun h ↦ Or.inl (h ▸ hce)) (fun h ↦ Or.inr (h ▸ hce))⟩
          exact hrv (hru.trans hadj.reachable)
        · push Not at hη
          simp [Equiv.swap_apply_of_ne_of_ne hη.1 hη.2]
    · rfl

private lemma swapExtKempe_isSome [DecidableEq κ] (G : Graph α β) (φ : E(G) → Option κ)
    (α_col γ_col : κ) (s : α) (e : E(G)) :
    (swapExtKempe G φ α_col γ_col s e).isSome ↔ (φ e).isSome := by
  unfold swapExtKempe; split_ifs <;> simp

private lemma isMaxExt_swapExtKempe {G : Graph α β} [DecidableEq κ] [Fintype E(G)]
    {E_Q : Finset E(G)} {c₀ : E_Q → κ} {φ : E(G) → Option κ}
    (hmax : IsMaxExt G E_Q c₀ φ) (α_col γ_col : κ) (s : α)
    (havoid : ∀ e : E_Q, (c₀ e = α_col ∨ c₀ e = γ_col) →
      ¬ ∃ z, G.Inc e.1.1 z ∧ (extKempeGraph G φ α_col γ_col).Reachable s z) :
    IsMaxExt G E_Q c₀ (swapExtKempe G φ α_col γ_col s) := by
  have hprop : IsProperExt G E_Q c₀ (swapExtKempe G φ α_col γ_col s) := by
    refine ⟨fun e₁ e₂ v η h₁ h₂ hc₁ hc₂ ↦ ?_, fun e ↦ ?_⟩
    · rw [swapExtKempe_apply_of_inc α_col γ_col s v h₁] at hc₁
      rw [swapExtKempe_apply_of_inc α_col γ_col s v h₂] at hc₂
      cases hce₁ : φ e₁ with
      | none => simp [hce₁] at hc₁
      | some η₁ =>
        cases hce₂ : φ e₂ with
        | none => simp [hce₂] at hc₂
        | some η₂ =>
          simp only [hce₁, hce₂, Option.map_some, Option.some.injEq] at hc₁ hc₂
          have hinj : Function.Injective (by classical exact
              if (extKempeGraph G φ α_col γ_col).Reachable s v then
                (Equiv.swap α_col γ_col : κ → κ) else id) := by
            split_ifs
            · exact (Equiv.swap α_col γ_col).injective
            · exact Function.injective_id
          exact hmax.1.1 e₁ e₂ v η₁ h₁ h₂ hce₁ (hinj (hc₁.trans hc₂.symm) ▸ hce₂)
    · classical
      unfold swapExtKempe
      rw [hmax.1.2 e]
      by_cases hc : c₀ e = α_col ∨ c₀ e = γ_col
      · have hnot := havoid e hc; simp [hnot]
      · push Not at hc
        split_ifs
        · simp [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
        · rfl
  refine ⟨hprop, fun ψ hψ ↦ ?_⟩
  have hcnt : coloredCount G (swapExtKempe G φ α_col γ_col s) = coloredCount G φ := by
    dsimp [coloredCount]; congr 1; ext e; simp [swapExtKempe_isSome]
  rw [hcnt]; exact hmax.2 ψ hψ

private lemma isFree_swapExtKempe_of_not_reachable [DecidableEq κ] {G : Graph α β}
    {φ : E(G) → Option κ} {α_col γ_col : κ} {s v : α}
    (hnot : ¬ (extKempeGraph G φ α_col γ_col).Reachable s v) {η : κ}
    (hfree : IsFree G φ v η) :
    IsFree G (swapExtKempe G φ α_col γ_col s) v η := by
  intro e he hcol
  rw [swapExtKempe_apply_of_inc α_col γ_col s v he] at hcol
  simp only [hnot, ↓reduceIte, Option.map_id] at hcol
  exact hfree e he hcol

private lemma isFree_swapExtKempe_swap_of_reachable [DecidableEq κ] {G : Graph α β}
    {φ : E(G) → Option κ} {α_col γ_col : κ} {s v : α}
    (hreach : (extKempeGraph G φ α_col γ_col).Reachable s v) {η : κ}
    (hfree : IsFree G φ v η) :
    IsFree G (swapExtKempe G φ α_col γ_col s) v (Equiv.swap α_col γ_col η) := by
  intro e he hcol
  rw [swapExtKempe_apply_of_inc α_col γ_col s v he] at hcol
  simp only [hreach, ↓reduceIte] at hcol
  cases hce : φ e with
  | none => simp [hce] at hcol
  | some θ =>
    simp only [hce, Option.map_some, Option.some.injEq] at hcol
    exact hfree e he ((Equiv.swap α_col γ_col).injective hcol ▸ hce)

private lemma isFree_swapExtKempe_of_ne [DecidableEq κ] {G : Graph α β}
    {φ : E(G) → Option κ} {α_col γ_col η : κ} (hηα : η ≠ α_col) (hηγ : η ≠ γ_col)
    (s v : α) (hfree : IsFree G φ v η) :
    IsFree G (swapExtKempe G φ α_col γ_col s) v η := by
  by_cases hreach : (extKempeGraph G φ α_col γ_col).Reachable s v
  · simpa [Equiv.swap_apply_of_ne_of_ne hηα hηγ] using
      isFree_swapExtKempe_swap_of_reachable hreach hfree
  · exact isFree_swapExtKempe_of_not_reachable hreach hfree

private lemma isMultifanOut_take_swapExtKempe [DecidableEq κ] {G : Graph α β}
    {E_Q : Finset E(G)} {φ : E(G) → Option κ} {u : α} {F : List (E(G) × α)}
    (hF : IsMultifanOut G E_Q φ u F) {m : ℕ} (hm : m < F.length) {α_col γ_col : κ}
    (hno_αγ : ∀ (k : ℕ) (hk : k < F.length), k ≠ 0 → k ≤ m →
      φ (F[k]'hk).1 ≠ some α_col ∧ φ (F[k]'hk).1 ≠ some γ_col)
    (s : α) :
    IsMultifanOut G E_Q (swapExtKempe G φ α_col γ_col s) u (F.take (m + 1)) := by
  have hlen : (F.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  have hne : F.take (m + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨by rw [List.map_take]; exact hF.1.take,
    fun p hp ↦ hF.2.1 p (List.mem_of_mem_take hp), hne, fun _ ↦ ?_, fun k hk hk0 ↦ ?_⟩
  · have h0 := hF.2.2.2.1 hF.2.2.1
    have heq0 : ((F.take (m + 1))[0]'(List.length_pos_of_ne_nil hne)).1 =
        (F[0]'(List.length_pos_of_ne_nil hF.2.2.1)).1 := by simp [List.getElem_take]
    rw [heq0]; unfold swapExtKempe; split_ifs <;> simp [h0]
  · have hk_le : k ≤ m := by omega
    have hkF : k < F.length := lt_of_le_of_lt hk_le hm
    obtain ⟨p, hpk, a, ha_col, ha_free⟩ := hF.2.2.2.2 k hkF hk0
    obtain ⟨hne_α, hne_γ⟩ := hno_αγ k hkF hk0 hk_le
    have haα : a ≠ α_col := fun h ↦ hne_α (h ▸ ha_col)
    have haγ : a ≠ γ_col := fun h ↦ hne_γ (h ▸ ha_col)
    have hinc : G.Inc (F[k]'hkF).1.1 u := (hF.2.1 _ (List.getElem_mem _)).2.inc_left
    have ha_col' : swapExtKempe G φ α_col γ_col s (F[k]'hkF).1 = some a := by
      rw [swapExtKempe_apply_of_inc α_col γ_col s u hinc, ha_col]
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne haα haγ]
    refine ⟨p, hpk, a, by simpa [List.getElem_take] using ha_col', ?_⟩
    simpa [List.getElem_take] using isFree_swapExtKempe_of_ne haα haγ s _ ha_free

private lemma isMultifanOut_full_swapExtKempe [DecidableEq κ] {G : Graph α β}
    {E_Q : Finset E(G)} {φ : E(G) → Option κ} {u : α} {F : List (E(G) × α)}
    (hF : IsMultifanOut G E_Q φ u F) (i₁ : Fin F.length) {α_col γ_col : κ}
    (hno_α : ∀ (k : ℕ) (hk : k < F.length), φ (F[k]'hk).1 ≠ some α_col)
    (hno_γ_pre : ∀ (k : ℕ) (hk : k < F.length), k ≠ 0 → k ≤ i₁.1 → φ (F[k]'hk).1 ≠ some γ_col)
    (s : α)
    (hi₁_free' : IsFree G (swapExtKempe G φ α_col γ_col s) F[i₁].2
      (by classical exact if (extKempeGraph G φ α_col γ_col).Reachable s u then α_col else γ_col)) :
    IsMultifanOut G E_Q (swapExtKempe G φ α_col γ_col s) u F := by
  classical
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun _ ↦ ?_, fun k hk hk0 ↦ ?_⟩
  · have h0 := hF.2.2.2.1 hF.2.2.1
    unfold swapExtKempe; split_ifs <;> simp [h0]
  · obtain ⟨p, hpk, a, ha_col, ha_free⟩ := hF.2.2.2.2 k hk hk0
    have haα : a ≠ α_col := fun h ↦ hno_α k hk (h ▸ ha_col)
    have hinc : G.Inc (F[k]'hk).1.1 u := (hF.2.1 _ (List.getElem_mem _)).2.inc_left
    by_cases haγ : a = γ_col
    · subst haγ
      have hi₁_lt_k : i₁.1 < k := by by_contra hle; exact hno_γ_pre k hk hk0 (by omega) ha_col
      refine ⟨i₁.1, hi₁_lt_k, _, ?_, hi₁_free'⟩
      rw [swapExtKempe_apply_of_inc α_col a s u hinc, ha_col]
      split_ifs <;> simp
    · refine ⟨p, hpk, a, ?_, isFree_swapExtKempe_of_ne haα haγ s _ ha_free⟩
      rw [swapExtKempe_apply_of_inc α_col γ_col s u hinc, ha_col]
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne haα haγ]

/-- Under a maximum-cardinality proper extension `φ` of `c₀` having at least one color missing at
`u`, any color `γ : κ` is missing at most `4 * m - 1` neighbors of any `E_Q`-avoiding multifan `F`
at `u`. -/
theorem claim2_card_filter_free_le (G : Graph α β) [G.Loopless] [DecidableEq κ]
    [Fintype E(G)] {E_Q : Finset E(G)} {m : ℕ} (hm : 1 ≤ m) {c₀ : E_Q → κ}
    (hmultQ : ∀ a : κ, (Finset.univ.filter fun e : E_Q ↦ c₀ e = a).card ≤ m)
    {φ : E(G) → Option κ} (hmax : IsMaxExt G E_Q c₀ φ) {u : α} {F : List (E(G) × α)}
    (hF : IsMultifanOut G E_Q φ u F) (hfree_u : ∃ α_col : κ, IsFree G φ u α_col) (γ : κ) :
    (by classical exact (Finset.univ.filter fun i : Fin F.length ↦ IsFree G φ F[i].2 γ).card) ≤
      4 * m - 1 := by
  classical
  by_contra hlt
  let Y : Finset (Fin F.length) := Finset.univ.filter fun i : Fin F.length ↦ IsFree G φ F[i].2 γ
  have hY_card : 4 * m ≤ Y.card := by change ¬ Y.card ≤ 4 * m - 1 at hlt; omega
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  let i₁ : Fin F.length := Y.min' hY_ne
  have hi₁_mem : i₁ ∈ Y := Finset.min'_mem Y hY_ne
  have hi₁_free : IsFree G φ F[i₁].2 γ := (Finset.mem_filter.mp hi₁_mem).2
  have hi₁_min : ∀ j : Fin F.length, j < i₁ → ¬ IsFree G φ F[j].2 γ := fun j hj hfj ↦
    not_le_of_gt hj (Finset.min'_le Y j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩))
  obtain ⟨α_col, hα_u⟩ := hfree_u
  have hno_α_edge : ∀ (k : ℕ) (hk : k < F.length), φ (F[k]'hk).1 ≠ some α_col :=
    fun k hk hcol ↦ hα_u _ (hF.2.1 _ (List.getElem_mem _)).2.inc_left hcol
  have hno_γ_prefix : ∀ (k : ℕ) (hk : k < F.length), k ≠ 0 → k ≤ i₁.1 →
      φ (F[k]'hk).1 ≠ some γ := fun k hk hk0 hkle hcol ↦ by
    obtain ⟨p, hpk, a, ha_col, ha_free⟩ := hF.2.2.2.2 k hk hk0
    exact hi₁_min ⟨p, lt_trans hpk hk⟩ (Fin.lt_def.mpr (lt_of_lt_of_le hpk hkle))
      (Option.some.inj (ha_col.symm.trans hcol) ▸ ha_free)
  let H := extKempeGraph G φ α_col γ
  have hdeg2 := extKempeGraph_deg_le_two hmax.1 α_col γ
  let T : Finset α := insert u (Y.image fun y : Fin F.length ↦ F[y].2)
  have hF_inj : Function.Injective (fun y : Fin F.length ↦ F[y].2) := fun y₁ y₂ hy ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hF.1
      (i := y₁.1) (hi := by simp) (j := y₂.1) (hj := by simp)).1 (by simpa using hy))
  have hu_notMem_Yimg : u ∉ Y.image (fun y : Fin F.length ↦ F[y].2) := fun hmem ↦ by
    obtain ⟨y, _, hyu⟩ := Finset.mem_image.mp hmem
    exact (hF.2.1 _ (List.getElem_mem _)).2.ne hyu.symm
  have hT_card : 4 * m + 1 ≤ T.card := by
    have hcardT : T.card = 1 + Y.card := by
      change (insert u (Y.image fun y : Fin F.length ↦ F[y].2)).card = 1 + Y.card
      rw [Finset.card_insert_of_notMem hu_notMem_Yimg, Finset.card_image_of_injective Y hF_inj]
      omega
    omega
  have hT_deg1 : ∀ z ∈ T, ∀ w₁ w₂, H.Adj z w₁ → H.Adj z w₂ → w₁ = w₂ := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hzY
    · exact fun _ _ ↦ extKempeGraph_deg_le_one_left hmax.1 hα_u
    · obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hzY
      exact fun _ _ ↦ extKempeGraph_deg_le_one_right hmax.1 (Finset.mem_filter.mp hyY).2
  let E_Q_αγ : Finset E_Q := Finset.univ.filter fun e : E_Q ↦ c₀ e = α_col ∨ c₀ e = γ
  have hEQ_card : E_Q_αγ.card ≤ 2 * m := by
    have hsub : E_Q_αγ ⊆ (Finset.univ.filter fun e : E_Q ↦ c₀ e = α_col) ∪
        (Finset.univ.filter fun e : E_Q ↦ c₀ e = γ) := fun e he ↦
      (Finset.mem_filter.mp he).2.elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have h1 := hmultQ α_col; have h2 := hmultQ γ
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let endPt (e : E_Q) : α := (G.exists_isLink_of_mem_edgeSet e.1.2).choose
  let BadT : Finset α := E_Q_αγ.biUnion fun e ↦ T.filter fun z ↦ H.Reachable (endPt e) z
  have hBadT_card : BadT.card ≤ 4 * m :=
    calc BadT.card
        ≤ ∑ e ∈ E_Q_αγ, (T.filter fun z ↦ H.Reachable (endPt e) z).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E_Q_αγ, 2 :=
          Finset.sum_le_sum fun e _ ↦ card_filter_reachable_le_two hdeg2 hT_deg1 (endPt e)
      _ = E_Q_αγ.card * 2 := by simp
      _ ≤ 4 * m := by omega
  have hdiff_ne : (T \ BadT).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter T BadT
    have : (T ∩ BadT).card ≤ BadT.card := Finset.card_le_card Finset.inter_subset_right
    omega)
  obtain ⟨s, hs⟩ := hdiff_ne
  obtain ⟨hsT, hsBad⟩ := Finset.mem_sdiff.mp hs
  have havoid : ∀ e : E_Q, (c₀ e = α_col ∨ c₀ e = γ) →
      ¬ ∃ z, G.Inc e.1.1 z ∧ H.Reachable s z := by
    rintro e hec ⟨z, hinc, hsz⟩
    let hlink := (G.exists_isLink_of_mem_edgeSet e.1.2).choose_spec.choose_spec
    have hreach_end : H.Reachable (endPt e) z := by
      rcases hinc.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact .refl _
      · exact SimpleGraph.Adj.reachable ⟨hlink.ne, e.1, hlink,
          hec.imp (fun h ↦ (hmax.1.2 e).trans (congrArg some h))
            (fun h ↦ (hmax.1.2 e).trans (congrArg some h))⟩
    exact hsBad (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hec⟩,
      Finset.mem_filter.mpr ⟨hsT, hreach_end.trans hsz.symm⟩⟩)
  let φ' := swapExtKempe G φ α_col γ s
  have hmax' : IsMaxExt G E_Q c₀ φ' := isMaxExt_swapExtKempe hmax α_col γ s havoid
  have htake_fan : IsMultifanOut G E_Q φ' u (F.take (i₁.1 + 1)) :=
    isMultifanOut_take_swapExtKempe hF i₁.2
      (fun k hk hk0 hkle ↦ ⟨hno_α_edge k hk, hno_γ_prefix k hk hk0 hkle⟩) s
  have htake_len : (F.take (i₁.1 + 1)).length = i₁.1 + 1 := List.length_take_of_le i₁.2
  let idx₁ : Fin (F.take (i₁.1 + 1)).length := ⟨i₁.1, by omega⟩
  have htake_idx₁ : (F.take (i₁.1 + 1))[idx₁].2 = F[i₁].2 := by simp [idx₁, List.getElem_take]
  by_cases hru : H.Reachable s u
  · have hu_γ' : IsFree G φ' u γ := by
      simpa [φ', Equiv.swap_apply_left] using isFree_swapExtKempe_swap_of_reachable hru hα_u
    by_cases hri₁ : H.Reachable s F[i₁].2
    · have hi₁_α' : IsFree G φ' F[i₁].2 α_col := by
        simpa [φ', Equiv.swap_apply_right] using
          isFree_swapExtKempe_swap_of_reachable hri₁ hi₁_free
      obtain ⟨y₂, hy₂_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hi₁_mem]; omega : 0 < (Y.erase i₁).card)
      obtain ⟨hy₂_ne_i₁, hy₂Y⟩ := Finset.mem_erase.mp hy₂_er
      have hnry₂ : ¬ H.Reachable s F[y₂].2 := fun hry₂ ↦
        (not_reachable_both_of_deg_le_two hdeg2
          (hF.2.1 _ (List.getElem_mem _)).2.ne (hF.2.1 _ (List.getElem_mem _)).2.ne
          (fun h ↦ hy₂_ne_i₁.symm (hF_inj h))
          (hT_deg1 u (Finset.mem_insert_self u _))
          (hT_deg1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi₁_mem)))
          (hT_deg1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy₂Y)))).elim
          (· (hru.symm.trans hri₁)) (· (hru.symm.trans hry₂))
      have hy₂_γ' : IsFree G φ' F[y₂].2 γ :=
        isFree_swapExtKempe_of_not_reachable hnry₂ (Finset.mem_filter.mp hy₂Y).2
      have hru' : (extKempeGraph G φ α_col γ).Reachable s u := hru
      have hF' := isMultifanOut_full_swapExtKempe hF i₁ hno_α_edge hno_γ_prefix s
        (by simpa [hru'] using hi₁_α')
      exact claim1_not_both_free G hmax' hF' y₂ γ ⟨hu_γ', hy₂_γ'⟩
    · exact claim1_not_both_free G hmax' htake_fan idx₁ γ
        ⟨hu_γ', htake_idx₁ ▸ isFree_swapExtKempe_of_not_reachable hri₁ hi₁_free⟩
  · obtain ⟨y_r, hy_rY, hs_eq⟩ := Finset.mem_image.mp
      (Finset.mem_of_mem_insert_of_ne hsT fun h ↦ hru (h ▸ .refl s))
    have hu_α' : IsFree G φ' u α_col := isFree_swapExtKempe_of_not_reachable hru hα_u
    have hy_r_α' : IsFree G φ' F[y_r].2 α_col := by
      have hry_r : H.Reachable s F[y_r].2 := by rw [hs_eq]
      simpa [φ', Equiv.swap_apply_right] using
        isFree_swapExtKempe_swap_of_reachable hry_r (Finset.mem_filter.mp hy_rY).2
    by_cases hri₁ : H.Reachable s F[i₁].2
    · have hi₁_α' : IsFree G φ' F[i₁].2 α_col := by
        simpa [φ', Equiv.swap_apply_right] using
          isFree_swapExtKempe_swap_of_reachable hri₁ hi₁_free
      exact claim1_not_both_free G hmax' htake_fan idx₁ α_col ⟨hu_α', htake_idx₁ ▸ hi₁_α'⟩
    · have hi₁_γ' : IsFree G φ' F[i₁].2 γ := isFree_swapExtKempe_of_not_reachable hri₁ hi₁_free
      have hru' : ¬ (extKempeGraph G φ α_col γ).Reachable s u := hru
      have hF' := isMultifanOut_full_swapExtKempe hF i₁ hno_α_edge hno_γ_prefix s
        (by simpa [hru'] using hi₁_γ')
      exact claim1_not_both_free G hmax' hF' y_r α_col ⟨hu_α', hy_r_α'⟩

end MultifanClaims

end Papers.arxiv_2412_05352
