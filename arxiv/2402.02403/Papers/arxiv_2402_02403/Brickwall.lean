module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.BrickwallBlack

import Papers.arxiv_2402_02403.Involution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brick Wall Graph Routing Bound (Theorem 9)

This module proves **Theorem 9** (Section 4 of arXiv:2402.02403):

* `routingNumber_brickwall_le`: for all integers `n₁, n₂ ≥ 1`, `b₁ ≥ 2`, `b₂ ≥ 3`, `b₁ < b₂`
  with `b₂` odd,
  `rt(Brickwall_{n₁, n₂}^{b₁, b₂}) ≤ 1260 * (b₁ + b₂) * (n₁ + b₂ * n₂)`
  (proving `rt(Brickwall_{n₁, n₂}^{b₁, b₂}) = O((b₁ + b₂)(n₁ + b₂ * n₂))`).
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Theorem 9: General Routing Number Bound on `brickwallGraph` -/

/-- Partition `BrickwallVertex n₁ n₂ b₁ b₂` into 4 vertex colors:
`0`: black; `1`: `redEven ℓ j t` with `j < n₂`; `2`: `redEven ℓ n₂ t` (rightmost wall);
`3`: `redOdd ℓ j t`. -/
private def brickwallColor {n₁ n₂ b₁ b₂ : ℕ} : BrickwallVertex n₁ n₂ b₁ b₂ → Fin 4
  | .black _ _ => ⟨0, by omega⟩
  | .redEven _ j _ => if j.1 < n₂ then ⟨1, by omega⟩ else ⟨2, by omega⟩
  | .redOdd _ _ _ => ⟨3, by omega⟩

/-- On any C-path of length `2 * (h + 1) + (b₁ - 2)` (with `b₁ < b₂` and `Odd b₂`), map each red
interior position `t : Fin (b₁ - 2)` injectively to a distinct black position on the same C-path. -/
private def cPathParkIdx {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hlt : b₁ < b₂) (hodd : Odd b₂)
    (t : Fin (b₁ - 2)) : Fin (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) :=
  let h := (b₂ - 1) / 2
  have h2h : 2 * h = b₂ - 1 := by rcases hodd with ⟨k, rfl⟩; dsimp [h]; omega
  if ht : t.1 ≤ h then
    ⟨t.1, by omega⟩
  else
    ⟨h + 1 + (b₁ - 2) + (t.1 - (h + 1)), by omega⟩

/-- Restrict an involution `park` (`park * park = 1`) to the pairs touching a predicate `T`. -/
private def restrictInvol {α : Type*} (park : Equiv.Perm α) (hinv : park * park = 1)
    (T : α → Prop) [DecidablePred T] : Equiv.Perm α :=
  let f : α → α := fun v ↦ if T v ∨ T (park v) then park v else v
  have hpp : ∀ x, park (park x) = x := fun x ↦ by
    have := DFunLike.congr_fun hinv x; simpa [Equiv.Perm.mul_apply] using this
  have hf : Function.Involutive f := by
    intro v
    by_cases h1 : T v ∨ T (park v)
    · have h2 : T (park v) ∨ T v := h1.symm
      simp only [f, h1, ite_true, hpp, h2]
    · simp only [f, h1, ite_false]
  hf.toPerm f

private theorem restrictInvol_apply {α : Type*} (park : Equiv.Perm α) (hinv : park * park = 1)
    (T : α → Prop) [DecidablePred T] (v : α) :
    restrictInvol park hinv T v = if T v ∨ T (park v) then park v else v := rfl

/-- For each color `c : Fin 4`, there is an explicit involution `park c` sending every vertex of
color `c` to a black vertex, fixing every red vertex of color `≠ c`, such that any sub-involution
supported on a subset of the `(red, black)` pairs of `park c` has routing distance `≤ b₁ + b₂`. -/
private theorem exists_color_parking {n₁ n₂ b₁ b₂ : ℕ}
    (hn₂ : 1 ≤ n₂) (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hlt : b₁ < b₂) (hodd : Odd b₂)
    (c : Fin 4) :
    ∃ (park : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂)) (hinv : park * park = 1),
      (∀ v, brickwallColor v = c → (park v).isBlack = true) ∧
      (∀ v, v.isBlack = false → brickwallColor v ≠ c → park v = v) ∧
      (∀ v, park v ≠ v → brickwallColor v = c ∨ brickwallColor (park v) = c) ∧
      (∀ (T : BrickwallVertex n₁ n₂ b₁ b₂ → Prop) [DecidablePred T],
        (∀ v, T v → brickwallColor v = c) →
        routingDist (brickwallGraph n₁ n₂ b₁ b₂) (restrictInvol park hinv T) ≤ b₁ + b₂) := by
  classical
  let h := (b₂ - 1) / 2
  have h2h : 2 * h = b₂ - 1 := by rcases hodd with ⟨k, rfl⟩; dsimp [h]; omega
  -- Directly construct the 4 cases (`c = 0`: `park = 1`; `c = 1`: `evenRightPath`;
  -- `c = 2`: `evenLeftPath` at `j = n₂ - 1`; `c = 3`: `oddLeftPath`)!
  have hpark_inj : Function.Injective (cPathParkIdx hb₁ hb₂ hlt hodd) := by
    intro t₁ t₂ heq
    simp only [cPathParkIdx] at heq
    split_ifs at heq with h1 h2
    · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this)
    · exfalso; have := congrArg Fin.val heq; dsimp at this; omega
    · exfalso; have := congrArg Fin.val heq; dsimp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  have hpark_ne_red : ∀ (t₁ t₂ : Fin (b₁ - 2)),
      (cPathParkIdx hb₁ hb₂ hlt hodd t₁).1 ≠ h + 1 + t₂.1 := by
    intro t₁ t₂
    simp only [cPathParkIdx]
    split_ifs <;> (dsimp; omega)
  have hpark_isBlack : ∀ {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
      {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
      {hcBound : ∀ d ≤ h, (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
      (t : Fin (b₁ - 2)),
      (cPathFun rTop rBot cWall goRight redOf hcBound (cPathParkIdx hb₁ hb₂ hlt hodd t)).isBlack =
        true := by
    intro rTop rBot cWall goRight redOf hcBound t
    by_cases ht : t.1 ≤ h
    · have hidx : cPathParkIdx hb₁ hb₂ hlt hodd t = ⟨t.1, by omega⟩ := by
        simp [cPathParkIdx, h, ht]
      have ht' : t.1 ≤ (b₂ - 1) / 2 := ht
      rw [hidx, cPathFun_of_le ht']
      exact BrickwallVertex.isBlack_black _ _
    · have hidx : cPathParkIdx hb₁ hb₂ hlt hodd t =
          ⟨h + 1 + (b₁ - 2) + (t.1 - (h + 1)), by omega⟩ := by
        simp [cPathParkIdx, h, ht]
      have hnot1 : ¬ (h + 1 + (b₁ - 2) + (t.1 - (h + 1)) ≤ (b₂ - 1) / 2) := by omega
      have hnot2 : ¬ (h + 1 + (b₁ - 2) + (t.1 - (h + 1)) < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := by
        omega
      rw [hidx, cPathFun_of_ge hnot1 hnot2]
      exact BrickwallVertex.isBlack_black _ _
  have hred_at : ∀ {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
      {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
      {hcBound : ∀ d ≤ h, (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
      (t : Fin (b₁ - 2)),
      cPathFun rTop rBot cWall goRight redOf hcBound ⟨h + 1 + t.1, by omega⟩ = redOf t := by
    intro rTop rBot cWall goRight redOf hcBound t
    have hn1 : ¬ (h + 1 + t.1 ≤ (b₂ - 1) / 2) := by omega
    have hy2 : h + 1 + t.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) := by omega
    rw [cPathFun_of_mid hn1 hy2]
    congr 1; exact Fin.ext (by dsimp [h]; omega)
  -- Helper: given a `brickwallCPaths idx` sublist `segs` where every `s ∈ segs` swaps ONLY its
  -- red vertices `(h + 1 + t)` with its black vertices `cPathParkIdx t`, construct `park` and
  -- prove the sub-involution bound!
  have hfrom_segs : ∀ (segs : List (Σ L : ℕ, {φ : pathGraph (L + 1) →g brickwallGraph n₁ n₂ b₁ b₂ //
        Function.Injective φ}))
      (hlen_eq : ∀ s ∈ segs, s.1 + 1 = 2 * (h + 1) + (b₁ - 2))
      (hdisj : segs.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1))
      (hbl : ∀ s (hs : s ∈ segs) (t : Fin (b₁ - 2)),
        (s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
          by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩).isBlack = true)
      (hcol : ∀ s (hs : s ∈ segs) (t : Fin (b₁ - 2)),
        brickwallColor (s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩) = c)
      (hcov : ∀ v, brickwallColor v = c →
        ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ = v),
      ∃ (park : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂)) (hinv : park * park = 1),
        (∀ v, brickwallColor v = c → (park v).isBlack = true) ∧
        (∀ v, v.isBlack = false → brickwallColor v ≠ c → park v = v) ∧
        (∀ v, park v ≠ v → brickwallColor v = c ∨ brickwallColor (park v) = c) ∧
        (∀ (T : BrickwallVertex n₁ n₂ b₁ b₂ → Prop) [DecidablePred T],
          (∀ v, T v → brickwallColor v = c) →
          routingDist (brickwallGraph n₁ n₂ b₁ b₂) (restrictInvol park hinv T) ≤ b₁ + b₂) := by
    intro segs hlen_eq hdisj hbl hcol hcov
    -- Define `park` by swapping `s.2.1 ⟨h + 1 + t, _⟩` with `s.2.1 ⟨cPathParkIdx t, _⟩` on `segs`
    have huniq_seg : ∀ s₁ ∈ segs, ∀ s₂ ∈ segs, ∀ v,
        v ∈ Set.range s₁.2.1 → v ∈ Set.range s₂.2.1 → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ v hv₁ hv₂
      by_contra hne
      rcases List.pairwise_iff_getElem.mp hdisj with hpw
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hs₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hs₂
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
      rcases lt_or_gt_of_ne hi_ne with hlt' | hgt'
      · exact Set.disjoint_left.mp (hpw i₁ i₂ hi₁ hi₂ hlt') hv₁ hv₂
      · exact Set.disjoint_left.mp (hpw i₂ i₁ hi₂ hi₁ hgt') hv₂ hv₁
    let f : BrickwallVertex n₁ n₂ b₁ b₂ → BrickwallVertex n₁ n₂ b₁ b₂ := fun v ↦
      if h1 : ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ = v then
        let s := h1.choose
        let hs := h1.choose_spec.choose
        let t := h1.choose_spec.choose_spec.choose
        s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
          by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩
      else if h2 : ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
            by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ = v then
        let s := h2.choose
        let hs := h2.choose_spec.choose
        let t := h2.choose_spec.choose_spec.choose
        s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩
      else v
    have hf_red : ∀ s (hs : s ∈ segs) (t : Fin (b₁ - 2)),
        f (s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩) =
          s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
            by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ := by
      intro s hs t
      have hex : ∃ (s' : _) (hs' : s' ∈ segs), ∃ t' : Fin (b₁ - 2),
          s'.2.1 ⟨h + 1 + t'.1, by rw [hlen_eq s' hs']; omega⟩ =
            s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ := ⟨s, hs, t, rfl⟩
      simp only [f, dite_eq_left hex]
      have hsEq : hex.choose = s :=
        huniq_seg hex.choose hex.choose_spec.choose s hs _
          ⟨_, hex.choose_spec.choose_spec.choose_spec⟩ ⟨_, rfl⟩
      have hcongr : ∀ {s₁ s₂ : Σ L : ℕ, {φ : pathGraph (L + 1) →g brickwallGraph n₁ n₂ b₁ b₂ //
            Function.Injective φ}} (hs₁ : s₁ ∈ segs) (hs₂ : s₂ ∈ segs) (t₁ t₂ : Fin (b₁ - 2)),
          s₁ = s₂ →
          s₁.2.1 ⟨h + 1 + t₁.1, by rw [hlen_eq s₁ hs₁]; omega⟩ =
            s₂.2.1 ⟨h + 1 + t₂.1, by rw [hlen_eq s₂ hs₂]; omega⟩ →
          s₁.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t₁).1,
            by rw [hlen_eq s₁ hs₁]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t₁).2⟩ =
          s₂.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t₂).1,
            by rw [hlen_eq s₂ hs₂]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t₂).2⟩ := by
        rintro s₁ s₂ hs₁ hs₂ t₁ t₂ rfl hEq
        have := congrArg Fin.val (s₁.2.2 hEq)
        have ht : t₁ = t₂ := Fin.ext (by dsimp at this; omega)
        subst ht; rfl
      exact hcongr hex.choose_spec.choose hs _ t hsEq hex.choose_spec.choose_spec.choose_spec
    have hf_blk : ∀ s (hs : s ∈ segs) (t : Fin (b₁ - 2)),
        f (s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
            by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩) =
          s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ := by
      intro s hs t
      have hno1 : ¬ ∃ (s' : _) (hs' : s' ∈ segs), ∃ t' : Fin (b₁ - 2),
          s'.2.1 ⟨h + 1 + t'.1, by rw [hlen_eq s' hs']; omega⟩ =
            s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
              by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ := by
        rintro ⟨s', hs', t', hEq⟩
        have hsEq := huniq_seg s' hs' s hs _ ⟨_, hEq⟩ ⟨_, rfl⟩
        subst hsEq
        have := congrArg Fin.val (s'.2.2 hEq)
        exact hpark_ne_red t t' (by dsimp at this; exact this.symm)
      have hex2 : ∃ (s' : _) (hs' : s' ∈ segs), ∃ t' : Fin (b₁ - 2),
          s'.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t').1,
            by rw [hlen_eq s' hs']; exact (cPathParkIdx hb₁ hb₂ hlt hodd t').2⟩ =
            s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
              by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ := ⟨s, hs, t, rfl⟩
      simp only [f, dite_eq_right hno1, dite_eq_left hex2]
      have hsEq : hex2.choose = s :=
        huniq_seg hex2.choose hex2.choose_spec.choose s hs _
          ⟨_, hex2.choose_spec.choose_spec.choose_spec⟩ ⟨_, rfl⟩
      have hcongr : ∀ {s₁ s₂ : Σ L : ℕ, {φ : pathGraph (L + 1) →g brickwallGraph n₁ n₂ b₁ b₂ //
            Function.Injective φ}} (hs₁ : s₁ ∈ segs) (hs₂ : s₂ ∈ segs) (t₁ t₂ : Fin (b₁ - 2)),
          s₁ = s₂ →
          s₁.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t₁).1,
            by rw [hlen_eq s₁ hs₁]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t₁).2⟩ =
          s₂.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t₂).1,
            by rw [hlen_eq s₂ hs₂]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t₂).2⟩ →
          s₁.2.1 ⟨h + 1 + t₁.1, by rw [hlen_eq s₁ hs₁]; omega⟩ =
            s₂.2.1 ⟨h + 1 + t₂.1, by rw [hlen_eq s₂ hs₂]; omega⟩ := by
        rintro s₁ s₂ hs₁ hs₂ t₁ t₂ rfl hEq
        have hinj := congrArg Fin.val (s₁.2.2 hEq)
        have ht : t₁ = t₂ := hpark_inj (Fin.ext (by simpa using hinj))
        subst ht; rfl
      exact hcongr hex2.choose_spec.choose hs _ t hsEq hex2.choose_spec.choose_spec.choose_spec
    have hf_inv : Function.Involutive f := by
      intro v
      by_cases h1 : ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ = v
      · rcases h1 with ⟨s, hs, t, rfl⟩
        rw [hf_red s hs t, hf_blk s hs t]
      · by_cases h2 : ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
            s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
              by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ = v
        · rcases h2 with ⟨s, hs, t, rfl⟩
          rw [hf_blk s hs t, hf_red s hs t]
        · have hfv : f v = v := by simp only [f, dite_eq_right h1, dite_eq_right h2]
          rw [hfv, hfv]
    let park : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) := hf_inv.toPerm f
    refine ⟨park, by ext v; exact hf_inv v, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨s, hs, t, rfl⟩ := hcov v hv
      change (f _).isBlack = true
      rw [hf_red s hs t]
      exact hbl s hs t
    · intro v hv hne
      change f v = v
      have hno1 : ¬ ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ = v := by
        rintro ⟨s, hs, t, rfl⟩; exact hne (hcol s hs t)
      have hno2 : ¬ ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
            by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ = v := by
        rintro ⟨s, hs, t, rfl⟩; exact Bool.false_ne_true (hv.symm.trans (hbl s hs t))
      simp only [f, dite_eq_right hno1, dite_eq_right hno2]
    · intro v hne
      change f v ≠ v at hne
      by_cases h1 : ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
          s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ = v
      · rcases h1 with ⟨s, hs, t, rfl⟩
        exact Or.inl (hcol s hs t)
      · by_cases h2 : ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
            s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
              by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ = v
        · rcases h2 with ⟨s, hs, t, rfl⟩
          right
          change brickwallColor (f _) = c
          rw [hf_blk s hs t]
          exact hcol s hs t
        · exfalso; exact hne (by simp only [f, dite_eq_right h1, dite_eq_right h2])
    · intro T _ hT
      refine routingDist_le_of_disjoint_paths segs
        (fun s hs ↦ by rw [hlen_eq s hs]; omega) hdisj _ ?_ ?_
      · intro s hs w
        rw [restrictInvol_apply]
        change (if T (s.2.1 w) ∨ T (f (s.2.1 w)) then f (s.2.1 w) else s.2.1 w) ∈ Set.range s.2.1
        split_ifs
        · by_cases h1 : ∃ (s' : _) (hs' : s' ∈ segs), ∃ t : Fin (b₁ - 2),
              s'.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s' hs']; omega⟩ = s.2.1 w
          · rcases h1 with ⟨s', hs', t, hEq⟩
            have hsEq := huniq_seg s' hs' s hs _ ⟨_, hEq⟩ ⟨w, rfl⟩
            subst hsEq
            rw [← hEq, hf_red s' hs' t]
            exact ⟨_, rfl⟩
          · by_cases h2 : ∃ (s' : _) (hs' : s' ∈ segs), ∃ t : Fin (b₁ - 2),
                s'.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
                  by rw [hlen_eq s' hs']; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ = s.2.1 w
            · rcases h2 with ⟨s', hs', t, hEq⟩
              have hsEq := huniq_seg s' hs' s hs _ ⟨_, hEq⟩ ⟨w, rfl⟩
              subst hsEq
              rw [← hEq, hf_blk s' hs' t]
              exact ⟨_, rfl⟩
            · have hfv : f (s.2.1 w) = s.2.1 w := by
                simp only [f, dite_eq_right h1, dite_eq_right h2]
              rw [hfv]; exact ⟨w, rfl⟩
        · exact ⟨w, rfl⟩
      · intro v hv
        have hfv : f v = v := by
          have hno1 : ¬ ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
              s.2.1 ⟨h + 1 + t.1, by rw [hlen_eq s hs]; omega⟩ = v := by
            rintro ⟨s, hs, t, rfl⟩; exact hv s hs ⟨_, rfl⟩
          have hno2 : ¬ ∃ (s : _) (hs : s ∈ segs), ∃ t : Fin (b₁ - 2),
              s.2.1 ⟨(cPathParkIdx hb₁ hb₂ hlt hodd t).1,
                by rw [hlen_eq s hs]; exact (cPathParkIdx hb₁ hb₂ hlt hodd t).2⟩ = v := by
            rintro ⟨s, hs, t, rfl⟩; exact hv s hs ⟨_, rfl⟩
          simp only [f, dite_eq_right hno1, dite_eq_right hno2]
        rw [restrictInvol_apply]
        change (if T v ∨ T (f v) then f v else v) = v
        split_ifs
        · exact hfv
        · rfl
  have hmem_finProd : ∀ {a b : ℕ} (x : Fin a) (y : Fin b),
      (x, y) ∈ (List.finRange a).flatMap fun x' ↦ (List.finRange b).map fun y' ↦ (x', y') :=
    fun x y ↦ List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
      List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩
  have hcast_apply : ∀ {M₁ M₂ : ℕ} (hEq : M₁ = M₂)
      (φ : pathGraph M₂ →g brickwallGraph n₁ n₂ b₁ b₂) (i : Fin M₁),
      (hEq ▸ φ : pathGraph M₁ →g brickwallGraph n₁ n₂ b₁ b₂) i = φ ⟨i.1, hEq ▸ i.2⟩ := by
    intro M₁ M₂ hEq φ i; subst hEq; rfl
  fin_cases c
  · -- Color `0`: black vertices (`park = 1`)
    refine ⟨1, by simp, ?_, ?_, ?_, ?_⟩
    · intro v hv; cases v with
      | black _ _ => exact BrickwallVertex.isBlack_black _ _
      | redEven _ j _ =>
        exfalso; simp only [brickwallColor] at hv; split_ifs at hv <;> simp [Fin.ext_iff] at hv
      | redOdd _ _ _ => exfalso; simp [brickwallColor] at hv
    · intro v _ _; rfl
    · intro v hne; exact absurd rfl hne
    · intro T _ _
      have hsub1 : restrictInvol (1 : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂))
          (by simp) T = 1 := by
        ext v; simp [restrictInvol_apply]
      rw [hsub1, routingDist_one]; exact Nat.zero_le _
  · -- Color `1`: `redEven ℓ j t` with `j < n₂` (parked via `brickwallCPaths 0`)
    refine hfrom_segs (brickwallCPaths hb₁ hb₂ hodd ⟨0, by omega⟩) ?_
      (brickwallCPaths_pairwise_disjoint hb₁ hb₂ hodd ⟨0, by omega⟩) ?_ ?_ ?_
    · intro s hs
      rw [brickwallCPaths_zero] at hs
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; dsimp; omega
    · intro s hs t
      rw [brickwallCPaths_zero] at hs
      rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
      dsimp only; rw [hcast_apply (by omega), (evenRightPath hb₁ hb₂ hodd ℓ j).2.2]
      exact hpark_isBlack t
    · intro s hs t
      rw [brickwallCPaths_zero] at hs
      rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
      dsimp only; rw [hcast_apply (by omega), (evenRightPath hb₁ hb₂ hodd ℓ j).2.2, hred_at]
      simp [brickwallColor, j.2]
    · intro v hv
      cases v with
      | black _ _ => simp [brickwallColor] at hv
      | redOdd _ _ _ => simp [brickwallColor] at hv
      | redEven ℓ j t =>
        have hj : j.1 < n₂ := by
          simp only [brickwallColor] at hv; split_ifs at hv with hlt'
          · exact hlt'
          · simp [Fin.ext_iff] at hv
        refine ⟨_, List.mem_map.mpr ⟨(ℓ, ⟨j.1, hj⟩), hmem_finProd ℓ ⟨j.1, hj⟩, rfl⟩, t, ?_⟩
        dsimp only
        rw [hcast_apply (by omega), (evenRightPath hb₁ hb₂ hodd ℓ ⟨j.1, hj⟩).2.2, hred_at]
  · -- Color `2`: `redEven ℓ n₂ t` (parked via `evenLeftPath` at `j = n₂ - 1`)
    let L := 2 * (h + 1) + (b₁ - 2) - 1
    have hL : L + 1 = 2 * (h + 1) + (b₁ - 2) := by omega
    let segsR : List (Σ L' : ℕ, {φ : pathGraph (L' + 1) →g brickwallGraph n₁ n₂ b₁ b₂ //
        Function.Injective φ}) :=
      (List.finRange ((n₁ + 1) / 2)).map fun ℓ ↦
        let P := evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ ⟨n₂ - 1, by omega⟩
        ⟨L, ⟨hL ▸ P.1, cast_hom_inj hL P.1 P.2.1⟩⟩
    have hdisjR : segsR.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1) := by
      simp only [segsR, List.pairwise_map]
      refine (List.nodup_finRange _).imp fun {ℓ₁ ℓ₂} hne ↦ ?_
      have hrange_eq : ∀ {M₁ M₂ : ℕ} (hEq : M₁ = M₂)
          (φ : pathGraph M₂ →g brickwallGraph n₁ n₂ b₁ b₂),
          Set.range (hEq ▸ φ : pathGraph M₁ →g brickwallGraph n₁ n₂ b₁ b₂) = Set.range φ := by
        intro M₁ M₂ hEq φ; subst hEq; rfl
      rw [hrange_eq hL, hrange_eq hL, Set.disjoint_left]
      intro v hv₁ hv₂
      rcases hv₁ with ⟨i₁, hi₁⟩
      rcases hv₂ with ⟨i₂, hi₂⟩
      have hm1 := mem_range_cPathFun
        ⟨i₁, ((evenLeftPath hb₁ hb₂ hodd ℓ₁ ⟨n₂ - 1, by omega⟩).2.2 i₁).symm.trans hi₁⟩
      have hm2 := mem_range_cPathFun
        ⟨i₂, ((evenLeftPath hb₁ hb₂ hodd ℓ₂ ⟨n₂ - 1, by omega⟩).2.2 i₂).symm.trans hi₂⟩
      rcases hm1 with ⟨_, _, rfl, hr₁, _⟩ | ⟨t₁, ht₁⟩ <;>
        rcases hm2 with ⟨_, _, hEq, hr₂, _⟩ | ⟨t₂, ht₂⟩
      · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with h | h <;>
          (have := congrArg Fin.val h; dsimp at this; exact hne (Fin.ext (by omega)))
      · cases ht₂
      · cases ht₁; cases hEq
      · cases (ht₁.trans ht₂.symm); exact hne rfl
    refine hfrom_segs segsR ?_ hdisjR ?_ ?_ ?_
    · intro s hs; rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; dsimp; omega
    · intro s hs t
      rcases List.mem_map.mp hs with ⟨ℓ, _, rfl⟩
      dsimp only; rw [hcast_apply hL, (evenLeftPath hb₁ hb₂ hodd ℓ ⟨n₂ - 1, by omega⟩).2.2]
      exact hpark_isBlack t
    · intro s hs t
      rcases List.mem_map.mp hs with ⟨ℓ, _, rfl⟩
      dsimp only; rw [hcast_apply hL, (evenLeftPath hb₁ hb₂ hodd ℓ ⟨n₂ - 1, by omega⟩).2.2, hred_at]
      have hge : ¬ (n₂ - 1 + 1 < n₂) := by omega
      simp [brickwallColor, hge]
    · intro v hv
      cases v with
      | black _ _ => simp [brickwallColor] at hv
      | redOdd _ _ _ => simp [brickwallColor] at hv
      | redEven ℓ j t =>
        have hj : j.1 = n₂ := by
          simp only [brickwallColor] at hv; split_ifs at hv with hlt'
          · simp [Fin.ext_iff] at hv
          · omega
        refine ⟨_, List.mem_map.mpr ⟨ℓ, List.mem_finRange ℓ, rfl⟩, t, ?_⟩
        dsimp only
        rw [hcast_apply hL, (evenLeftPath hb₁ hb₂ hodd ℓ ⟨n₂ - 1, by omega⟩).2.2, hred_at]
        congr 1; exact Fin.ext (by dsimp; omega)
  · -- Color `3`: `redOdd ℓ j t` (parked via `brickwallCPaths 2`)
    refine hfrom_segs (brickwallCPaths hb₁ hb₂ hodd ⟨2, by omega⟩) ?_
      (brickwallCPaths_pairwise_disjoint hb₁ hb₂ hodd ⟨2, by omega⟩) ?_ ?_ ?_
    · intro s hs
      rw [brickwallCPaths_two] at hs
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; dsimp; omega
    · intro s hs t
      rw [brickwallCPaths_two] at hs
      rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
      dsimp only; rw [hcast_apply (by omega), (oddLeftPath hb₁ hb₂ hodd ℓ j).2.2]
      exact hpark_isBlack t
    · intro s hs t
      rw [brickwallCPaths_two] at hs
      rcases List.mem_map.mp hs with ⟨⟨ℓ, j⟩, _, rfl⟩
      dsimp only; rw [hcast_apply (by omega), (oddLeftPath hb₁ hb₂ hodd ℓ j).2.2, hred_at]
      rfl
    · intro v hv
      cases v with
      | black _ _ => simp [brickwallColor] at hv
      | redEven _ j _ =>
        simp only [brickwallColor] at hv; split_ifs at hv <;> simp [Fin.ext_iff] at hv
      | redOdd ℓ j t =>
        refine ⟨_, List.mem_map.mpr ⟨(ℓ, j), hmem_finProd ℓ j, rfl⟩, t, ?_⟩
        dsimp only; rw [hcast_apply (by omega), (oddLeftPath hb₁ hb₂ hodd ℓ j).2.2, hred_at]

/-- Any involution `σ` on `brickwallGraph` whose moved pairs all have colors `{a, b}` (`a ≤ b`
in `Fin 4`) can be routed in at most `63 * (b₁ + b₂) * (n₁ + b₂ * n₂)` rounds. -/
private theorem routingDist_brickwall_colorPair {n₁ n₂ b₁ b₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hlt : b₁ < b₂) (hodd : Odd b₂)
    (a b : Fin 4) (hab : a ≤ b)
    (σ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂)) (hinv : σ * σ = 1)
    (hcol : ∀ v, σ v ≠ v →
      (brickwallColor v = a ∧ brickwallColor (σ v) = b) ∨
      (brickwallColor v = b ∧ brickwallColor (σ v) = a)) :
    routingDist (brickwallGraph n₁ n₂ b₁ b₂) σ ≤ 63 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by
  classical
  have hconn := brickwallGraph_connected hn₁ hn₂ hb₁ hb₂ hodd
  have hreal : ∀ τ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂),
      ∃ p : RoutingProtocol (brickwallGraph n₁ n₂ b₁ b₂), RoutingProtocol.perm p = τ :=
    fun τ ↦ let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn τ; ⟨p, hp⟩
  have hσσ : ∀ v, σ (σ v) = v := fun v ↦ by
    have := DFunLike.congr_fun hinv v; simpa [Equiv.Perm.mul_apply] using this
  obtain ⟨parkA, hparkA_inv, hparkA_blk, hparkA_fix, hparkA_supp, hparkA_dist⟩ :=
    exists_color_parking (n₁ := n₁) hn₂ hb₁ hb₂ hlt hodd a
  have hparkA_self : ∀ v, parkA (parkA v) = v := fun v ↦ by
    have := DFunLike.congr_fun hparkA_inv v; simpa [Equiv.Perm.mul_apply] using this
  have hparkA_le : routingDist (brickwallGraph n₁ n₂ b₁ b₂) parkA ≤ b₁ + b₂ := by
    have h := hparkA_dist (fun v ↦ brickwallColor v = a) (fun _ hv ↦ hv)
    have hEq : restrictInvol parkA hparkA_inv (fun v ↦ brickwallColor v = a) = parkA := by
      ext v
      rw [restrictInvol_apply]
      by_cases hv : brickwallColor v = a ∨ brickwallColor (parkA v) = a
      · simp [hv]
      · simp only [hv, ite_false]
        by_contra hne
        exact hv (hparkA_supp v (Ne.symm hne))
    rw [← hEq]; exact h
  have hblk_pos : 1 ≤ n₁ + b₂ * n₂ := by omega
  have hstep_le : b₁ + b₂ ≤ (b₁ + b₂) * (n₁ + b₂ * n₂) :=
    Nat.le_mul_of_pos_right _ hblk_pos
  by_cases heq : a = b
  · -- Same color `a = b`: `τ := parkA * σ * parkA` is black-only!
    subst heq
    let τ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) := parkA * σ * parkA
    have hτ_blk : ∀ v, v.isBlack = false → τ v = v := by
      intro v hred
      simp only [τ, Equiv.Perm.mul_apply]
      by_cases hmov : σ (parkA v) = parkA v
      · rw [hmov, hparkA_self]
      · exfalso
        have hcol_p : brickwallColor (parkA v) = a := by
          rcases hcol (parkA v) hmov with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hbl := hparkA_blk (parkA v) hcol_p
        rw [hparkA_self] at hbl
        exact Bool.false_ne_true (hred.symm.trans hbl)
    have hτ_le := routingDist_brickwall_black hn₁ hn₂ hb₁ hb₂ hodd τ hτ_blk
    have hσ_fact : parkA * (τ * parkA) = σ := by
      ext v; simp [τ, Equiv.Perm.mul_apply, hparkA_self]
    have h1 := routingDist_mul_le (hreal parkA) (hreal τ)
    have h2 := routingDist_mul_le (hreal (τ * parkA)) (hreal parkA)
    rw [hσ_fact] at h2
    nlinarith
  · -- Distinct colors `a < b`: conjugate by `parkA`, then apply black-red swap via `parkB`!
    have hne_ab : a ≠ b := heq
    let σ' : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) := parkA * σ * parkA
    have hσ'_self : ∀ v, σ' (σ' v) = v := fun v ↦ by
      simp [σ', Equiv.Perm.mul_apply, hparkA_self, hσσ]
    have hb_not_black : ∀ v : BrickwallVertex n₁ n₂ b₁ b₂,
        brickwallColor v = b → v.isBlack = false := by
      intro v hv
      have hb0 : b ≠ ⟨0, by omega⟩ := by
        intro h0
        have : a.1 < b.1 := lt_of_le_of_ne hab (fun h ↦ hne_ab (Fin.ext h))
        rw [h0] at this; dsimp at this; omega
      cases v with
      | black _ _ => exact absurd hv hb0.symm
      | redEven _ _ _ => exact BrickwallVertex.isBlack_redEven _ _ _
      | redOdd _ _ _ => exact BrickwallVertex.isBlack_redOdd _ _ _
    have hparkA_fixB : ∀ v, brickwallColor v = b → parkA v = v :=
      fun v hv ↦ hparkA_fix v (hb_not_black v hv) (hv.symm ▸ hne_ab.symm)
    -- Every moved pair of `σ'` swaps a black vertex in `S` with a color-`b` vertex in `T`!
    let S : Finset (BrickwallVertex n₁ n₂ b₁ b₂) :=
      Finset.univ.filter fun v ↦ v.isBlack = true ∧ σ' v ≠ v
    let T : Finset (BrickwallVertex n₁ n₂ b₁ b₂) :=
      Finset.univ.filter fun v ↦ brickwallColor v = b ∧ σ' v ≠ v
    have hσ'_S_to_T : ∀ v ∈ S, σ' v ∈ T := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hblv, hmov⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by
        intro hfix; exact hmov (by rw [← hfix, hσ'_self])⟩
      have hmov_p : σ (parkA v) ≠ parkA v := by
        intro hfix; exact hmov (by simp [σ', Equiv.Perm.mul_apply, hfix, hparkA_self])
      rcases hcol (parkA v) hmov_p with ⟨ha_p, hb_sp⟩ | ⟨hb_p, ha_sp⟩
      · have := hparkA_fixB (σ (parkA v)) hb_sp
        simpa [σ', Equiv.Perm.mul_apply, this] using hb_sp
      · exfalso
        have hpv := hparkA_fixB (parkA v) hb_p
        rw [hparkA_self] at hpv
        exact Bool.false_ne_true ((hb_not_black (parkA v) hb_p).symm.trans (hpv ▸ hblv))
    have hσ'_T_to_S : ∀ v ∈ T, σ' v ∈ S := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hbv, hmov⟩
      have hpv : parkA v = v := hparkA_fixB v hbv
      have hmov_s : σ v ≠ v := by
        intro hfix
        exact hmov (by simp [σ', Equiv.Perm.mul_apply, hpv, hfix])
      have ha_sv : brickwallColor (σ v) = a := by
        rcases hcol v hmov_s with ⟨ha, _⟩ | ⟨_, ha⟩
        · exact absurd (hbv.symm.trans ha) hne_ab.symm
        · exact ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by
        intro hfix; exact hmov (by rw [← hfix, hσ'_self])⟩
      simpa [σ', Equiv.Perm.mul_apply, hpv] using hparkA_blk (σ v) ha_sv
    have hσ'_moved_mem : ∀ v, σ' v ≠ v → v ∈ S ∨ v ∈ T := by
      intro v hmov
      cases hbl : v.isBlack
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hmov⟩
        by_contra hnb
        -- If `v` is red of color `≠ b`: if color `= a`, `parkA v` is black so `σ (parkA v)` would
        -- need `parkA v` to have color `a` or `b` (impossible since `v` is red);
        -- if color `≠ a`, `parkA v = v`, so `σ v` cannot move `v`!
        by_cases hva : brickwallColor v = a
        · have hpv_bl : (parkA v).isBlack = true := hparkA_blk v hva
          have hmov_p : σ (parkA v) ≠ parkA v := by
            intro hfix; exact hmov (by simp [σ', Equiv.Perm.mul_apply, hfix, hparkA_self])
          have hpv_c0 : brickwallColor (parkA v) = ⟨0, by omega⟩ := by
            cases hq : parkA v <;> simp_all [brickwallColor]
          rcases hcol (parkA v) hmov_p with ⟨ha0, _⟩ | ⟨hb0, _⟩
          · have : a = ⟨0, by omega⟩ := ha0.symm.trans hpv_c0
            rw [this] at hva
            cases v with
            | black _ _ => simp at hbl
            | redEven _ j _ =>
              simp only [brickwallColor] at hva; split_ifs at hva <;> simp [Fin.ext_iff] at hva
            | redOdd _ _ _ => simp [brickwallColor, Fin.ext_iff] at hva
          · have : b = ⟨0, by omega⟩ := hb0.symm.trans hpv_c0
            have hlt' : a.1 < b.1 := lt_of_le_of_ne hab (fun h ↦ hne_ab (Fin.ext h))
            rw [this] at hlt'; dsimp at hlt'; omega
        · have hpv : parkA v = v := hparkA_fix v hbl hva
          have hmov_s : σ v ≠ v := by
            intro hfix; exact hmov (by simp [σ', Equiv.Perm.mul_apply, hpv, hfix])
          rcases hcol v hmov_s with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hva h1
          · exact hnb h1
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl, hmov⟩
    obtain ⟨parkB, hparkB_inv, hparkB_blk, hparkB_fix, _, hparkB_dist⟩ :=
      exists_color_parking (n₁ := n₁) hn₂ hb₁ hb₂ hlt hodd b
    have hparkB_self : ∀ v, parkB (parkB v) = v := fun v ↦ by
      have := DFunLike.congr_fun hparkB_inv v; simpa [Equiv.Perm.mul_apply] using this
    let swapT : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) :=
      restrictInvol parkB hparkB_inv (fun v ↦ v ∈ T)
    have hswapT_le : routingDist (brickwallGraph n₁ n₂ b₁ b₂) swapT ≤ b₁ + b₂ :=
      hparkB_dist (fun v ↦ v ∈ T) (fun v hv ↦ (Finset.mem_filter.mp hv).2.1)
    -- Build a black-only permutation `β` sending `u ∈ S` to `parkB (σ' u) ∈ parkB '' T`!
    let Bset : Finset (BrickwallVertex n₁ n₂ b₁ b₂) :=
      Finset.univ.filter fun v ↦ v.isBlack = true
    let U : Finset (BrickwallVertex n₁ n₂ b₁ b₂) := T.image parkB
    have hS_sub : S ⊆ Bset := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
    have hU_sub : U ⊆ Bset := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hparkB_blk t (Finset.mem_filter.mp ht).2.1⟩
    have hcard_SU : S.card = U.card := by
      have hSU : S.card = T.card := by
        refine Finset.card_bij (fun u _ ↦ σ' u) hσ'_S_to_T
          (fun _ _ _ _ h ↦ σ'.injective h)
          (fun t ht ↦ ⟨σ' t, hσ'_T_to_S t ht, hσ'_self t⟩)
      rw [hSU, Finset.card_image_of_injective T parkB.injective]
    have hcard_comp : (Bset \ S).card = (Bset \ U).card := by
      rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_sdiff_of_subset hU_sub, hcard_SU]
    have hbij_comp : Nonempty ({x // x ∈ Bset \ S} ≃ {y // y ∈ Bset \ U}) :=
      Fintype.card_eq.mp (by simpa only [Fintype.card_coe] using hcard_comp)
    let eComp := hbij_comp.some
    let fβ : BrickwallVertex n₁ n₂ b₁ b₂ → BrickwallVertex n₁ n₂ b₁ b₂ := fun v ↦
      if hvS : v ∈ S then parkB (σ' v)
      else if hvB : v ∈ Bset then (eComp ⟨v, Finset.mem_sdiff.mpr ⟨hvB, hvS⟩⟩).1
      else v
    have hfβ_inj : Function.Injective fβ := by
      intro x y hxy
      simp only [fβ] at hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · simp only [hxS, hyS, dite_true] at hxy
        exact σ'.injective (parkB.injective hxy)
      · simp only [hxS, dite_true, hyS, dite_false] at hxy
        split_ifs at hxy with hyB
        · exfalso
          have hmemU : parkB (σ' x) ∈ U := Finset.mem_image.mpr ⟨σ' x, hσ'_S_to_T x hxS, rfl⟩
          exact (Finset.mem_sdiff.mp (eComp ⟨y, _⟩).2).2 (hxy ▸ hmemU)
        · exfalso
          have hmemB : parkB (σ' x) ∈ Bset :=
            hU_sub (Finset.mem_image.mpr ⟨σ' x, hσ'_S_to_T x hxS, rfl⟩)
          exact hyB (hxy ▸ hmemB)
      · simp only [hxS, dite_false, hyS, dite_true] at hxy
        split_ifs at hxy with hxB
        · exfalso
          have hmemU : parkB (σ' y) ∈ U := Finset.mem_image.mpr ⟨σ' y, hσ'_S_to_T y hyS, rfl⟩
          exact (Finset.mem_sdiff.mp (eComp ⟨x, _⟩).2).2 (hxy.symm ▸ hmemU)
        · exfalso
          have hmemB : parkB (σ' y) ∈ Bset :=
            hU_sub (Finset.mem_image.mpr ⟨σ' y, hσ'_S_to_T y hyS, rfl⟩)
          exact hxB (hxy.symm ▸ hmemB)
      · simp only [hxS, hyS, dite_false] at hxy
        by_cases hxB : x ∈ Bset <;> by_cases hyB : y ∈ Bset
        · simp only [hxB, hyB, dite_true] at hxy
          have := eComp.injective (Subtype.ext hxy)
          exact congrArg Subtype.val this
        · simp only [hxB, dite_true, hyB, dite_false] at hxy
          exfalso; exact hyB (hxy ▸ (Finset.mem_sdiff.mp (eComp ⟨x, _⟩).2).1)
        · simp only [hxB, dite_false, hyB, dite_true] at hxy
          exfalso; exact hxB (hxy.symm ▸ (Finset.mem_sdiff.mp (eComp ⟨y, _⟩).2).1)
        · simp only [hxB, hyB, dite_false] at hxy
          exact hxy
    let β : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) :=
      Equiv.ofBijective fβ (Finite.injective_iff_bijective.mp hfβ_inj)
    have hβ_red : ∀ v, v.isBlack = false → β v = v := by
      intro v hv
      have hnoS : v ∉ S := fun h ↦ Bool.false_ne_true (hv.symm.trans (Finset.mem_filter.mp h).2.1)
      have hnoB : v ∉ Bset := fun h ↦ Bool.false_ne_true (hv.symm.trans (Finset.mem_filter.mp h).2)
      change fβ v = v
      simp only [fβ, dite_eq_right hnoS, dite_eq_right hnoB]
    have hβinv_red : ∀ v, v.isBlack = false → β⁻¹ v = v := by
      intro v hv
      apply β.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hβ_red v hv]
    have hβ_S : ∀ u ∈ S, β u = parkB (σ' u) := fun u hu ↦ by
      change fβ u = _; simp only [fβ, dite_eq_left hu]
    -- Verify `σ' = β⁻¹ * swapT * β`!
    have hσ'_fact : β⁻¹ * swapT * β = σ' := by
      ext v
      simp only [Equiv.Perm.mul_apply]
      by_cases hvS : v ∈ S
      · have h1 : β v = parkB (σ' v) := hβ_S v hvS
        have ht : σ' v ∈ T := hσ'_S_to_T v hvS
        have h2 : swapT (parkB (σ' v)) = σ' v := by
          change (if parkB (σ' v) ∈ T ∨ parkB (parkB (σ' v)) ∈ T then
            parkB (parkB (σ' v)) else _) = _
          rw [hparkB_self]
          simp [ht]
        have hred : (σ' v).isBlack = false := hb_not_black (σ' v) (Finset.mem_filter.mp ht).2.1
        rw [h1, h2, hβinv_red (σ' v) hred]
      · by_cases hvT : v ∈ T
        · have hred : v.isBlack = false := hb_not_black v (Finset.mem_filter.mp hvT).2.1
          have h1 : β v = v := hβ_red v hred
          have h2 : swapT v = parkB v := by
            change (if v ∈ T ∨ parkB v ∈ T then parkB v else v) = parkB v
            simp [hvT]
          have h3 : parkB v = β (σ' v) := by
            rw [hβ_S (σ' v) (hσ'_T_to_S v hvT), hσ'_self]
          rw [h1, h2, h3, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        · have hfix : σ' v = v := by
            by_contra hmov
            rcases hσ'_moved_mem v hmov with h | h
            · exact hvS h
            · exact hvT h
          rw [hfix]
          -- Show `swapT (β v) = β v` (so `β⁻¹ (swapT (β v)) = v`)!
          have hswap_fix : swapT (β v) = β v := by
            change (if β v ∈ T ∨ parkB (β v) ∈ T then parkB (β v) else β v) = β v
            have hnot1 : β v ∉ T := by
              intro hmemT
              have hred_b : (β v).isBlack = false :=
                hb_not_black (β v) (Finset.mem_filter.mp hmemT).2.1
              have hvEq : β v = v := by
                have := hβinv_red (β v) hred_b
                rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
                exact this.symm
              exact hvT (hvEq ▸ hmemT)
            have hnot2 : parkB (β v) ∉ T := by
              intro hmemT
              have hmemU : β v ∈ U := Finset.mem_image.mpr ⟨parkB (β v), hmemT, hparkB_self _⟩
              by_cases hvB : v ∈ Bset
              · have hβv : β v = (eComp ⟨v, Finset.mem_sdiff.mpr ⟨hvB, hvS⟩⟩).1 := by
                  change fβ v = _; simp only [fβ, dite_eq_right hvS, dite_eq_left hvB]
                exact (Finset.mem_sdiff.mp (eComp ⟨v, _⟩).2).2 (hβv ▸ hmemU)
              · have hβv : β v = v := by
                  change fβ v = _; simp only [fβ, dite_eq_right hvS, dite_eq_right hvB]
                exact hvB (hβv ▸ hU_sub hmemU)
            simp [hnot1, hnot2]
          rw [hswap_fix, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hβ_le := routingDist_brickwall_black hn₁ hn₂ hb₁ hb₂ hodd β hβ_red
    have hβinv_le := routingDist_brickwall_black hn₁ hn₂ hb₁ hb₂ hodd β⁻¹ hβinv_red
    have hσ'_le : routingDist (brickwallGraph n₁ n₂ b₁ b₂) σ' ≤
        60 * (b₁ + b₂) * (n₁ + b₂ * n₂) + (b₁ + b₂) := by
      have h1 := routingDist_mul_le (hreal β) (hreal swapT)
      have h2 := routingDist_mul_le (hreal (swapT * β)) (hreal β⁻¹)
      have hassoc : β⁻¹ * (swapT * β) = σ' := by simpa only [mul_assoc] using hσ'_fact
      rw [hassoc] at h2
      nlinarith
    have hσ_fact : parkA * (σ' * parkA) = σ := by
      ext v; simp [σ', Equiv.Perm.mul_apply, hparkA_self]
    have h1 := routingDist_mul_le (hreal parkA) (hreal σ')
    have h2 := routingDist_mul_le (hreal (σ' * parkA)) (hreal parkA)
    rw [hσ_fact] at h2
    nlinarith

/-- **Theorem 9** (Section 4 of arXiv:2402.02403): for all integers `n₁, n₂ ≥ 1`, `b₁ ≥ 2`,
`b₂ ≥ 3`, `b₁ < b₂` with `b₂` odd, the routing number of the `(n₁, n₂, b₁, b₂)`-brick wall graph
satisfies
`rt(Brickwall_{n₁, n₂}^{b₁, b₂}) ≤ 1260 * (b₁ + b₂) * (n₁ + b₂ * n₂)`
(i.e. `O((b₁ + b₂)(n₁ + b₂ n₂))`). -/
theorem routingNumber_brickwall_le {n₁ n₂ b₁ b₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hlt : b₁ < b₂) (hodd : Odd b₂) :
    routingNumber (brickwallGraph n₁ n₂ b₁ b₂) ≤ 1260 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by
  classical
  have hconn := brickwallGraph_connected hn₁ hn₂ hb₁ hb₂ hodd
  have hreal : ∀ τ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂),
      ∃ p : RoutingProtocol (brickwallGraph n₁ n₂ b₁ b₂), RoutingProtocol.perm p = τ :=
    fun τ ↦ let ⟨p, hp, _⟩ := RoutingProtocol.exists_of_connected hconn τ; ⟨p, hp⟩
  -- Any involution `σ` decomposes into 10 commuting color-pair involutions (`a ≤ b` in `Fin 4`)!
  have hinv_le : ∀ σ : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂), σ * σ = 1 →
      routingDist (brickwallGraph n₁ n₂ b₁ b₂) σ ≤ 630 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by
    intro σ hinv
    have hσσ : ∀ v, σ (σ v) = v := fun v ↦ by
      have := DFunLike.congr_fun hinv v; simpa [Equiv.Perm.mul_apply] using this
    let pairs : List (Fin 4 × Fin 4) :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]
    let pairOf (v : BrickwallVertex n₁ n₂ b₁ b₂) : Fin 4 × Fin 4 :=
      (min (brickwallColor v) (brickwallColor (σ v)), max (brickwallColor v) (brickwallColor (σ v)))
    have hpair_symm : ∀ v, pairOf (σ v) = pairOf v := fun v ↦ by
      simp [pairOf, hσσ, min_comm, max_comm]
    let comp (p : Fin 4 × Fin 4) : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) :=
      let f v := if pairOf v = p then σ v else v
      have hf : Function.Involutive f := by
        intro v
        by_cases h1 : pairOf v = p
        · have h2 : pairOf (σ v) = p := (hpair_symm v).trans h1
          simp [f, h1, h2, hσσ]
        · simp [f, h1]
      hf.toPerm f
    have hcomp_dist : ∀ p ∈ pairs,
        routingDist (brickwallGraph n₁ n₂ b₁ b₂) (comp p) ≤ 63 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by
      intro p hp
      have hp_le : p.1 ≤ p.2 := by
        simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine routingDist_brickwall_colorPair hn₁ hn₂ hb₁ hb₂ hlt hodd p.1 p.2 hp_le (comp p) ?_ ?_
      · ext v
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        change (if pairOf (if pairOf v = p then σ v else v) = p then
          σ (if pairOf v = p then σ v else v) else if pairOf v = p then σ v else v) = v
        by_cases h1 : pairOf v = p
        · simp [h1, (hpair_symm v).trans h1, hσσ]
        · simp [h1]
      · intro v hne
        have h1 : pairOf v = p := by
          by_contra hnot
          exact hne (by change (if pairOf v = p then σ v else v) = v; simp [hnot])
        have hcv : comp p v = σ v := by
          change (if pairOf v = p then σ v else v) = σ v; simp [h1]
        rw [hcv]
        have hmin : min (brickwallColor v) (brickwallColor (σ v)) = p.1 := congrArg Prod.fst h1
        have hmax : max (brickwallColor v) (brickwallColor (σ v)) = p.2 := congrArg Prod.snd h1
        rcases le_total (brickwallColor v) (brickwallColor (σ v)) with hle | hle
        · left; rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax; exact ⟨hmin, hmax⟩
        · right; rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax; exact ⟨hmax, hmin⟩
    -- Fold product over `ls ⊆ pairs` (`ls.Nodup`)
    have hfold : ∀ (ls : List (Fin 4 × Fin 4)), (∀ p ∈ ls, p ∈ pairs) → ls.Nodup →
        let prod : Equiv.Perm (BrickwallVertex n₁ n₂ b₁ b₂) :=
          ls.foldr (fun p acc ↦ comp p * acc) 1
        routingDist (brickwallGraph n₁ n₂ b₁ b₂) prod ≤
          ls.length * (63 * (b₁ + b₂) * (n₁ + b₂ * n₂)) ∧
        ∀ v, prod v = if pairOf v ∈ ls then σ v else v := by
      intro ls
      induction ls with
      | nil =>
        intro _ _
        exact ⟨by simp, fun v ↦ by simp⟩
      | cons p rest ih =>
        intro hsub hnd
        rcases List.nodup_cons.mp hnd with ⟨hnotmem, hrest_nd⟩
        obtain ⟨hdist_r, heval_r⟩ := ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq)) hrest_nd
        dsimp only at hdist_r heval_r ⊢
        refine ⟨?_, fun v ↦ ?_⟩
        · have h1 := routingDist_mul_le (hreal (rest.foldr (fun q acc ↦ comp q * acc) 1))
            (hreal (comp p))
          have hp_d := hcomp_dist p (hsub p List.mem_cons_self)
          simp only [List.foldr_cons, List.length_cons]
          have : (rest.length + 1) * (63 * (b₁ + b₂) * (n₁ + b₂ * n₂)) =
              rest.length * (63 * (b₁ + b₂) * (n₁ + b₂ * n₂)) +
              63 * (b₁ + b₂) * (n₁ + b₂ * n₂) := by ring
          omega
        · simp only [List.foldr_cons, Equiv.Perm.mul_apply, heval_r v, List.mem_cons]
          by_cases hmem : pairOf v ∈ rest
          · rw [ite_eq_left hmem, ite_eq_left (Or.inr hmem)]
            have hne_p : pairOf (σ v) ≠ p := by
              rw [hpair_symm]; exact fun h ↦ hnotmem (h ▸ hmem)
            change (if pairOf (σ v) = p then σ (σ v) else σ v) = σ v
            simp [hne_p]
          · rw [ite_eq_right hmem]
            by_cases hvp : pairOf v = p
            · rw [ite_eq_left (Or.inl hvp)]
              change (if pairOf v = p then σ v else v) = σ v; simp [hvp]
            · rw [ite_eq_right (fun h ↦ h.elim hvp hmem)]
              change (if pairOf v = p then σ v else v) = v; simp [hvp]
    have hpairs_nd : pairs.Nodup := by decide
    obtain ⟨hdist_all, heval_all⟩ := hfold pairs (fun _ h ↦ h) hpairs_nd
    have hprod_eq : pairs.foldr (fun p acc ↦ comp p * acc) 1 = σ := by
      ext v
      rw [heval_all v]
      have hmem : pairOf v ∈ pairs := by
        dsimp only [pairOf]
        generalize brickwallColor v = c₁
        generalize brickwallColor (σ v) = c₂
        fin_cases c₁ <;> fin_cases c₂ <;> decide
      simp [hmem]
    rw [hprod_eq] at hdist_all
    have hlen_pairs : pairs.length = 10 := rfl
    rw [hlen_pairs] at hdist_all
    linarith
  -- Apply Lemma 1 (`exists_involution_mul_involution`) to any permutation `π`!
  rw [routingNumber_le_iff]
  intro π
  obtain ⟨σ₁, σ₂, hinv₁, hinv₂, rfl⟩ := exists_involution_mul_involution π
  have h1 := hinv_le σ₁ (isInvolution_iff_mul_self.mp hinv₁)
  have h2 := hinv_le σ₂ (isInvolution_iff_mul_self.mp hinv₂)
  have htri := routingDist_mul_le (hreal σ₂) (hreal σ₁)
  nlinarith

end Papers.arxiv_2402_02403
