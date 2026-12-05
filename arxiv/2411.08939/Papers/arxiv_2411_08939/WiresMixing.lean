module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.WiresRamified

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixing and Non-Membership in `L^0` for the Eight Wire and Corner Tilesets

Formalizes Sections 3.3–3.4 and Theorem 3.2 of Juliette Favereau and Mathieu Hoyrup, *Local
generation of tilings: the even bicolor Wang tilesets* (`arXiv:2411.08939v1`), proving that
`sec3T1`..`sec3T8` induce mixing `ℤ^2`-subshifts and do not lie in `L^0` (standard Lean axioms).

* `Papers.arxiv_2411_08939.sec3T4_white_boundary_extension` (Lemma 3.1),
* `Papers.arxiv_2411_08939.isMixing_sec3T1`..`isMixing_sec3T8`,
  `Papers.arxiv_2411_08939.isMixing_wangSubshift_of_sec3T2_subset`,
  `Papers.arxiv_2411_08939.isMixing_of_mem_sec3Tilesets` (Lemmas 3.2–3.3),
* `Papers.arxiv_2411_08939.not_inL0_sec3T1`..`not_inL0_sec3T8`,
  `Papers.arxiv_2411_08939.thm_wires_notC0` (Theorem 3.2).

Source: `arXiv:2411.08939v1` (`content2.tex`, Sections 3.2–3.4, lines 178–349). Errata: None.
-/

public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### Tile edge lemmas and elementary reflections -/

private theorem tile_edges :
    t0000 = ⟨false, false, false, false⟩ ∧ t1100 = ⟨true, true, false, false⟩ ∧
    t0110 = ⟨false, true, true, false⟩ ∧ t0011 = ⟨false, false, true, true⟩ ∧
    t1001 = ⟨true, false, false, true⟩ ∧ t1010 = ⟨true, false, true, false⟩ ∧
    t0101 = ⟨false, true, false, true⟩ := by
  rw [t0000_def, t1100_def, t0110_def, t0011_def, t1001_def, t1010_def, t0101_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reflection of a bicolor Wang tile across the vertical axis (`left ↔ right`). -/
def reflXTile (t : BicolorTile) : BicolorTile := ⟨t.right, t.top, t.left, t.bottom⟩
/-- Reflection of a bicolor Wang tile across the horizontal axis (`top ↔ bottom`). -/
def reflYTile (t : BicolorTile) : BicolorTile := ⟨t.left, t.bottom, t.right, t.top⟩
private def rot180Tile (t : BicolorTile) : BicolorTile := ⟨t.right, t.bottom, t.left, t.top⟩
private def reflDiagTile (t : BicolorTile) : BicolorTile := ⟨t.bottom, t.right, t.top, t.left⟩

private theorem rot180Tile_edges (t : BicolorTile) : (rot180Tile t).left = t.right ∧
    (rot180Tile t).top = t.bottom ∧ (rot180Tile t).right = t.left ∧
    (rot180Tile t).bottom = t.top := ⟨rfl, rfl, rfl, rfl⟩
private theorem rot180Tile_t0000 : rot180Tile t0000 = t0000 := by simp [rot180Tile, tile_edges]
private theorem reflDiagTile_invol (t : BicolorTile) :
    reflDiagTile (reflDiagTile t) = t := by cases t; rfl
private theorem reflDiagTile_t0000 : reflDiagTile t0000 = t0000 := by
  simp [reflDiagTile, tile_edges]
private theorem reflXTile_mem_sec3T4 {t} (ht : t ∈ sec3T4) : reflXTile t ∈ sec3T4 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem reflYTile_mem_sec3T4 {t} (ht : t ∈ sec3T4) : reflYTile t ∈ sec3T4 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem reflXTile_mem_sec3T7 {t} (ht : t ∈ sec3T7) : reflXTile t ∈ sec3T7 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem reflYTile_mem_sec3T7 {t} (ht : t ∈ sec3T7) : reflYTile t ∈ sec3T7 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem reflDiagTile_mem_sec3T4 {t} (ht : t ∈ sec3T4) : reflDiagTile t ∈ sec3T4 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem rot180Tile_mem_sec3T1 {t} (ht : t ∈ sec3T1) : rot180Tile t ∈ sec3T1 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem rot180Tile_mem_sec3T2 {t} (ht : t ∈ sec3T2) : rot180Tile t ∈ sec3T2 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide
private theorem reflDiagTile_mem_sec3T2 {t} (ht : t ∈ sec3T2) : reflDiagTile t ∈ sec3T2 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht <;> decide

private theorem vec2_step_x (a b : ℤ) : vec2 a b + vec2 1 0 = vec2 (a + 1) b := by
  rw [← vec2_add]; congr 1; ring
private theorem vec2_step_y (a b : ℤ) : vec2 a b + vec2 0 1 = vec2 a (b + 1) := by
  rw [← vec2_add]; congr 1; ring

private theorem reflDiag_wangSubshift {S : Set BicolorTile} {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift S) :
    (fun q : Zd 2 ↦ reflDiagTile (x (vec2 (q 1) (q 0)))) ∈ wangSubshift (reflDiagTile '' S) := by
  refine ⟨fun q ↦ mem_image_of_mem _ (hx.1 _), fun q ↦ ?_, fun q ↦ ?_⟩
  · have h := hx.2.2 (vec2 (q 1) (q 0))
    rwa [show vec2 (q 1) (q 0) + vec2 0 1 = vec2 ((q + vec2 1 0) 1) ((q + vec2 1 0) 0) by
      funext idx; fin_cases idx <;> simp [add_comm]] at h
  · have h := hx.2.1 (vec2 (q 1) (q 0))
    rwa [show vec2 (q 1) (q 0) + vec2 1 0 = vec2 ((q + vec2 0 1) 1) ((q + vec2 0 1) 0) by
      funext idx; fin_cases idx <;> simp [add_comm]] at h

private theorem zdDist_zero_le_iff {p : Zd 2} {N : ℕ} :
    N ≤ zdDist p 0 ↔ N ≤ (p 0).natAbs ∨ N ≤ (p 1).natAbs := by
  rw [zdDist_vec2]; simp [le_max_iff]

/-! ### Unified disjoint-support patching lemma for `cubeS 2 n` -/

private theorem areIndependent_cubeS_of_disjoint_support {S : Set BicolorTile} {n : ℕ} {p : Zd 2}
    {R : Set (Zd 2)} (hsub : (cubeS 2 n : Set (Zd 2)) ⊆ R) (hdisjR : Disjoint R (shiftSet p R))
    (hext : ∀ x ∈ wangSubshift S, ∃ y ∈ wangSubshift S,
      (∀ q ∈ cubeS 2 n, y q = x q) ∧ ∀ q ∉ R, y q = t0000) :
    AreIndependent (wangSubshift S) (cubeS 2 n) (shiftSet p (cubeS 2 n)) := by
  classical
  have hsub₂ : shiftSet p (cubeS 2 n : Set (Zd 2)) ⊆ shiftSet p R := fun q hq ↦
    mem_shiftSet_iff.mpr (hsub (mem_shiftSet_iff.mp hq))
  refine ⟨hdisjR.mono hsub hsub₂, fun π₁ π₂ ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩ ↦ ?_⟩
  obtain ⟨y₁, hy₁, hy₁S, hy₁R⟩ := hext x₁ hx₁
  obtain ⟨y₂₀, hy₂₀, hy₂₀S, hy₂₀R⟩ := hext (shift p x₂) ((wangSubshift S).mapsTo p hx₂)
  let y₂ : Zd 2 → BicolorTile := shift (-p) y₂₀
  have hy₂ : y₂ ∈ wangSubshift S := (wangSubshift S).mapsTo (-p) hy₂₀
  have hy₂R : ∀ q ∉ shiftSet p R, y₂ q = t0000 := fun q hq ↦ by
    simp only [y₂, shift_apply, neg_add_eq_sub]
    exact hy₂₀R _ fun hm ↦ hq (mem_shiftSet_iff.mpr hm)
  let y : Zd 2 → BicolorTile := fun q ↦ if q ∈ R then y₁ q else y₂ q
  refine ⟨y, ⟨fun q ↦ by dsimp [y]; split_ifs <;> first | exact hy₁.1 q | exact hy₂.1 q,
    fun q ↦ ?_, fun q ↦ ?_⟩, fun q ↦ ?_, fun q ↦ ?_⟩
  · by_cases hq : q ∈ R <;> by_cases hq1 : q + vec2 1 0 ∈ R <;> simp only [y, hq, hq1, ↓reduceIte]
    · exact hy₁.2.1 q
    · rw [hy₁.2.1 q, hy₁R _ hq1, ← hy₂.2.1 q, hy₂R _ (Set.disjoint_left.mp hdisjR hq)]
      simp [tile_edges]
    · rw [hy₂.2.1 q, hy₂R _ (Set.disjoint_left.mp hdisjR hq1), ← hy₁.2.1 q, hy₁R _ hq]
      simp [tile_edges]
    · exact hy₂.2.1 q
  · by_cases hq : q ∈ R <;> by_cases hq1 : q + vec2 0 1 ∈ R <;> simp only [y, hq, hq1, ↓reduceIte]
    · exact hy₁.2.2 q
    · rw [hy₁.2.2 q, hy₁R _ hq1, ← hy₂.2.2 q, hy₂R _ (Set.disjoint_left.mp hdisjR hq)]
      simp [tile_edges]
    · rw [hy₂.2.2 q, hy₂R _ (Set.disjoint_left.mp hdisjR hq1), ← hy₁.2.2 q, hy₁R _ hq]
      simp [tile_edges]
    · exact hy₂.2.2 q
  · simp only [y, hsub q.2, ↓reduceIte]; exact (hy₁S q.1 (Finset.mem_coe.mp q.2)).trans (hπ₁ q)
  · simp only [y, Set.disjoint_right.mp hdisjR (hsub₂ q.2), ↓reduceIte, y₂, shift_apply,
      neg_add_eq_sub, hy₂₀S (q.1 - p) (mem_shiftSet_iff.mp q.2), show p + (q.1 - p) = q.1 by abel]
    exact hπ₂ q

/-! ### First case: all four corners (`sec3T4` and `sec3T7`, Lemma 3.1) -/

private def pairLeft (b : Bool) : BicolorTile := if b then t0011 else t0110
private theorem pairLeft_spec (b : Bool) : pairLeft b ∈ sec3T4 ∧ (pairLeft b).left = false ∧
    (pairLeft b).top = !b ∧ (pairLeft b).right = true ∧ (pairLeft b).bottom = b := by
  cases b <;> refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> simp [pairLeft, tile_edges]

private def sec3T4RowStep (u : ℕ → Bool) : ℕ → (ℕ → BicolorTile) × (ℕ → Bool)
  | 0 => (fun _ ↦ t0000, fun _ ↦ false)
  | 1 => if u 0 then (fun j ↦ if j = 0 then t1001 else t0000, fun _ ↦ false)
         else (fun _ ↦ t0000, fun _ ↦ false)
  | k + 2 =>
    if u (k + 1) then let rc := sec3T4RowStep u k
      (fun j ↦ if j = k + 1 then t1001 else if j = k then pairLeft (u k) else rc.1 j,
       fun j ↦ if j = k + 1 then false else if j = k then !u k else rc.2 j)
    else let rc := sec3T4RowStep u (k + 1)
      (fun j ↦ if j = k + 1 then t0000 else rc.1 j, fun j ↦ if j = k + 1 then false else rc.2 j)

private theorem sec3T4RowStep_spec (u : ℕ → Bool) (m : ℕ) :
    (∀ j < m, (sec3T4RowStep u m).1 j ∈ sec3T4) ∧
    (∀ j < m, ((sec3T4RowStep u m).1 j).bottom = u j) ∧
    (∀ j < m, ((sec3T4RowStep u m).1 j).top = (sec3T4RowStep u m).2 j) ∧
    (∀ j, j + 1 < m → ((sec3T4RowStep u m).1 j).right = ((sec3T4RowStep u m).1 (j + 1)).left) ∧
    (1 ≤ m → ((sec3T4RowStep u m).1 (m - 1)).right = false) := by
  induction m using Nat.strong_induction_on with | ind m ih => ?_
  rcases m with _ | _ | k
  · exact ⟨fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega,
      fun _ h ↦ by omega, fun h ↦ by omega⟩
  · dsimp only [sec3T4RowStep]; split_ifs with hu0 <;> dsimp only
    · exact ⟨fun _ _ ↦ by split_ifs <;> decide,
        fun j _ ↦ by simp [show j = 0 by omega, hu0, tile_edges],
        fun _ _ ↦ by split_ifs <;> simp [tile_edges], fun _ h ↦ by omega,
        fun _ ↦ by simp [tile_edges]⟩
    · exact ⟨fun _ _ ↦ by decide,
        fun j _ ↦ by simp [show j = 0 by omega, Bool.eq_false_iff.mpr hu0, tile_edges],
        fun _ _ ↦ by simp [tile_edges], fun _ h ↦ by omega, fun _ ↦ by simp [tile_edges]⟩
  · obtain ⟨ih_mem1, ih_bot1, ih_top1, ih_hor1, ih_r1⟩ := ih (k + 1) (by omega)
    obtain ⟨ih_mem0, ih_bot0, ih_top0, ih_hor0, ih_r0⟩ := ih k (by omega)
    dsimp only [sec3T4RowStep]; by_cases huk1 : u (k + 1) = true
    · simp only [huk1, ↓reduceIte]; have hp := pairLeft_spec (u k)
      refine ⟨fun j _ ↦ by split_ifs <;> first | decide | exact hp.1 | exact ih_mem0 j (by omega),
        fun j _ ↦ ?_, fun j _ ↦ by split_ifs <;>
          first | simp [tile_edges] | exact hp.2.2.1 | exact ih_top0 j (by omega),
        fun j _ ↦ ?_, fun _ ↦ by simp [tile_edges]⟩
      · split_ifs with h1 h2
        · simp [h1, huk1, tile_edges]
        · exact h2 ▸ hp.2.2.2.2
        · exact ih_bot0 j (by omega)
      · by_cases hj_eq : j = k
        · simp [hj_eq, hp.2.2.2.1, tile_edges]
        · by_cases hj1_eq : j + 1 = k
          · have hr := (show j = k - 1 by omega) ▸ ih_r0 (by omega)
            simp [show j ≠ k + 1 by omega, hj_eq, hj1_eq, hr, hp.2.1]
          · simp [show j ≠ k + 1 by omega, hj_eq, hj1_eq, ih_hor0 j (by omega)]
    · simp only [huk1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun j _ ↦ by split_ifs <;> first | decide | exact ih_mem1 j (by omega),
        fun j _ ↦ ?_,
        fun j _ ↦ by split_ifs <;> first | simp [tile_edges] | exact ih_top1 j (by omega),
        fun j _ ↦ ?_, fun _ ↦ by simp [tile_edges]⟩
      · split_ifs with h1
        · simp [h1, Bool.eq_false_iff.mpr huk1, tile_edges]
        · exact ih_bot1 j (by omega)
      · by_cases hj_eq : j = k
        · have hr : ((sec3T4RowStep u (k + 1)).1 k).right = false := by
            simpa using ih_r1 (by omega : 1 ≤ k + 1)
          simp [hj_eq, hr, tile_edges]
        · simp [show j ≠ k + 1 by omega, hj_eq, ih_hor1 j (by omega)]

private def rightmostOnePlus (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0 | m + 1 => if u m then m + 1 else rightmostOnePlus u m
private theorem rightmostOnePlus_le (u : ℕ → Bool) (m : ℕ) : rightmostOnePlus u m ≤ m := by
  induction m with | zero => rfl | succ m ih => simp only [rightmostOnePlus]; split_ifs <;> omega
private theorem rightmostOnePlus_congr {u v : ℕ → Bool} {m : ℕ} (h : ∀ j < m, u j = v j) :
    rightmostOnePlus u m = rightmostOnePlus v m := by
  induction m with | zero => rfl | succ m ih =>
    simp only [rightmostOnePlus, h m (by omega), ih fun j hj ↦ h j (by omega)]

private theorem rightmostOnePlus_sec3T4RowStep_le (u : ℕ → Bool) (m : ℕ) :
    rightmostOnePlus (sec3T4RowStep u m).2 m ≤ rightmostOnePlus u m - 1 := by
  induction m using Nat.strong_induction_on with | ind m ih => ?_
  rcases m with _ | _ | k
  · rfl
  · simp only [sec3T4RowStep, rightmostOnePlus]; by_cases hu0 : u 0 = true <;> simp [hu0]
  · have htop : (sec3T4RowStep u (k + 2)).2 (k + 1) = false := by
      by_cases huk1 : u (k + 1) = true <;> simp [sec3T4RowStep, huk1]
    rw [show rightmostOnePlus (sec3T4RowStep u (k + 2)).2 (k + 2) =
      rightmostOnePlus (sec3T4RowStep u (k + 2)).2 (k + 1) by simp [rightmostOnePlus, htop]]
    by_cases huk1 : u (k + 1) = true
    · simp only [rightmostOnePlus, huk1, ↓reduceIte, Nat.add_sub_cancel]
      exact rightmostOnePlus_le (sec3T4RowStep u (k + 2)).2 (k + 1)
    · rw [rightmostOnePlus_congr (m := k + 1) (v := (sec3T4RowStep u (k + 1)).2) fun r _ ↦ by
        simp [sec3T4RowStep, huk1, show r ≠ k + 1 by omega]]
      simp only [rightmostOnePlus, huk1, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) (by omega)

private theorem eq_false_of_rightmostOnePlus_eq_zero {w : ℕ → Bool} :
    ∀ {m : ℕ}, rightmostOnePlus w m = 0 → ∀ j < m, w j = false
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, h0, j, hj => by
    simp only [rightmostOnePlus] at h0; split_ifs at h0 with hm
    exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (eq_false_of_rightmostOnePlus_eq_zero h0 j)
      fun h ↦ h ▸ Bool.eq_false_iff.mpr hm

private def sec3T4Step (n : ℕ) (u : ℕ → Bool) : ℕ → Bool := (sec3T4RowStep u n).2
private theorem iterate_sec3T4Step_zero (u : ℕ → Bool) (n : ℕ) :
    ∀ j < n, ((sec3T4Step n)^[n] u) j = false := by
  have hle : ∀ r : ℕ, rightmostOnePlus ((sec3T4Step n)^[r] u) n ≤ rightmostOnePlus u n - r := by
    intro r; induction r with | zero => simp | succ r ihr => ?_
    rw [Function.iterate_succ_apply']
    have := rightmostOnePlus_sec3T4RowStep_le ((sec3T4Step n)^[r] u) n
    dsimp [sec3T4Step] at *; omega
  exact eq_false_of_rightmostOnePlus_eq_zero <| by
    have := hle n; have := rightmostOnePlus_le u n; omega

private def sec3T4VertBand (x : Zd 2 → BicolorTile) (n i j : ℕ) : BicolorTile :=
  if j < n then x (vec2 i j)
  else (sec3T4RowStep ((sec3T4Step n)^[j - n] fun k ↦ (x (vec2 k ((n : ℤ) - 1))).top) n).1 i

private theorem sec3T4VertBand_spec {S : Set BicolorTile} (h4 : (sec3T4 : Set BicolorTile) ⊆ S)
    {x : Zd 2 → BicolorTile} (hx : x ∈ wangSubshift S) {n : ℕ} (hn : 1 ≤ n) :
    (∀ i < n, ∀ j < 2 * n, sec3T4VertBand x n i j ∈ S) ∧
    (∀ i, i + 1 < n → ∀ j < 2 * n,
      (sec3T4VertBand x n i j).right = (sec3T4VertBand x n (i + 1) j).left) ∧
    (∀ i < n, ∀ j, j + 1 < 2 * n →
      (sec3T4VertBand x n i j).top = (sec3T4VertBand x n i (j + 1)).bottom) ∧
    (∀ i < n, (sec3T4VertBand x n i (2 * n - 1)).top = false) ∧
    (∀ j, n ≤ j → j < 2 * n → (sec3T4VertBand x n (n - 1) j).right = false) := by
  let u₀ : ℕ → Bool := fun k ↦ (x (vec2 k ((n : ℤ) - 1))).top
  refine ⟨fun i hi j _ ↦ ?_, fun i hi j _ ↦ ?_, fun i hi j _ ↦ ?_, fun i hi ↦ ?_, fun j _ _ ↦ ?_⟩
  · dsimp [sec3T4VertBand]; split_ifs <;>
      first | exact hx.1 _ | exact h4 (Finset.mem_coe.mpr ((sec3T4RowStep_spec _ n).1 i hi))
  · dsimp [sec3T4VertBand]; split_ifs
    · have h := hx.2.1 (vec2 i j); rw [vec2_step_x] at h; exact h
    · exact (sec3T4RowStep_spec ((sec3T4Step n)^[j - n] u₀) n).2.2.2.1 i hi
  · by_cases hjn : j + 1 < n
    · simp only [sec3T4VertBand, show j < n by omega, hjn, ↓reduceIte]
      have h := hx.2.2 (vec2 i j); rw [vec2_step_y] at h; exact h
    · by_cases hjeq : j + 1 = n
      · simp only [sec3T4VertBand, show j < n by omega, hjn, ↓reduceIte]
        rw [(sec3T4RowStep_spec ((sec3T4Step n)^[j + 1 - n] u₀) n).2.1 i hi,
          show j + 1 - n = 0 by omega, Function.iterate_zero_apply]
        dsimp [u₀]; rw [show (j : ℤ) = (n : ℤ) - 1 by omega]
      · simp only [sec3T4VertBand, show ¬ (j < n) by omega, hjn, ↓reduceIte]
        rw [(sec3T4RowStep_spec ((sec3T4Step n)^[j - n] u₀) n).2.2.1 i hi,
          (sec3T4RowStep_spec ((sec3T4Step n)^[j + 1 - n] u₀) n).2.1 i hi,
          show j + 1 - n = (j - n) + 1 by omega, Function.iterate_succ_apply']; rfl
  · simp only [sec3T4VertBand, show ¬ (2 * n - 1 < n) by omega, ↓reduceIte]
    rw [(sec3T4RowStep_spec ((sec3T4Step n)^[2 * n - 1 - n] u₀) n).2.2.1 i hi,
      show 2 * n - 1 - n = n - 1 by omega, ← iterate_sec3T4Step_zero u₀ n i hi,
      show n = (n - 1) + 1 by omega, Function.iterate_succ_apply']; rfl
  · simp only [sec3T4VertBand, show ¬ (j < n) by omega, ↓reduceIte]
    exact (sec3T4RowStep_spec ((sec3T4Step n)^[j - n] u₀) n).2.2.2.2 hn

private def sec3T4Quad (x : Zd 2 → BicolorTile) (n i j : ℕ) : BicolorTile :=
  if i < n then sec3T4VertBand x n i j else if j < n then
    reflDiagTile (sec3T4VertBand (fun q ↦ reflDiagTile (x (vec2 (q 1) (q 0)))) n j i) else t0000

private theorem sec3T4Quad_spec {S : Set BicolorTile} (h4 : (sec3T4 : Set BicolorTile) ⊆ S)
    {x : Zd 2 → BicolorTile} (hx : x ∈ wangSubshift S) {n : ℕ} (hn : 1 ≤ n) :
    (∀ i < 2 * n, ∀ j < 2 * n, sec3T4Quad x n i j ∈ S) ∧
    (∀ i, i + 1 < 2 * n → ∀ j < 2 * n,
      (sec3T4Quad x n i j).right = (sec3T4Quad x n (i + 1) j).left) ∧
    (∀ i < 2 * n, ∀ j, j + 1 < 2 * n →
      (sec3T4Quad x n i j).top = (sec3T4Quad x n i (j + 1)).bottom) ∧
    (∀ j < 2 * n, (sec3T4Quad x n (2 * n - 1) j).right = false) ∧
    (∀ i < 2 * n, (sec3T4Quad x n i (2 * n - 1)).top = false) := by
  let xDiag : Zd 2 → BicolorTile := fun q ↦ reflDiagTile (x (vec2 (q 1) (q 0)))
  have h4Diag : (sec3T4 : Set BicolorTile) ⊆ reflDiagTile '' S := fun t ht ↦
    ⟨reflDiagTile t, h4 (Finset.mem_coe.mpr (reflDiagTile_mem_sec3T4 ht)), reflDiagTile_invol t⟩
  obtain ⟨hv_mem, hv_hor, hv_ver, hv_top, hv_right⟩ := sec3T4VertBand_spec h4 hx hn
  obtain ⟨hd_mem, hd_hor, hd_ver, hd_top, hd_right⟩ :=
    sec3T4VertBand_spec h4Diag (reflDiag_wangSubshift hx) hn
  refine ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_, fun j _ ↦ ?_, fun i _ ↦ ?_⟩
  · dsimp [sec3T4Quad]; split_ifs with hin hjn
    · exact hv_mem i hin j hj
    · obtain ⟨t, htS, hteq⟩ := hd_mem j hjn i hi; rwa [← hteq, reflDiagTile_invol]
    · exact h4 (Finset.mem_coe.mpr (by decide))
  · by_cases hi1n : i + 1 < n
    · simp only [sec3T4Quad, show i < n by omega, hi1n, ↓reduceIte]; exact hv_hor i hi1n j hj
    · by_cases hieq : i + 1 = n
      · simp only [sec3T4Quad, show i < n by omega, hi1n, ↓reduceIte]; by_cases hjn : j < n
        · simp only [hjn, ↓reduceIte]
          have hbot := (sec3T4RowStep_spec (fun k ↦ (xDiag (vec2 k ((n : ℤ) - 1))).top) n).2.1 j hjn
          change (sec3T4VertBand x n i j).right = (sec3T4VertBand xDiag n j (i + 1)).bottom
          rw [show i = n - 1 by omega, show n - 1 + 1 = n by omega]
          simp only [sec3T4VertBand, hjn, lt_irrefl, ↓reduceIte, tsub_self,
            Function.iterate_zero_apply, Nat.cast_sub hn, Nat.cast_one, hbot]; rfl
        · simp only [hjn, ↓reduceIte]
          rw [show i = n - 1 by omega, hv_right j (by omega) hj]; simp [tile_edges]
      · simp only [sec3T4Quad, show ¬ (i < n) by omega, hi1n, ↓reduceIte]; by_cases hjn : j < n
        · simp only [hjn, ↓reduceIte]; exact hd_ver j hjn i hi
        · simp [hjn, tile_edges]
  · by_cases hin : i < n
    · simp only [sec3T4Quad, hin, ↓reduceIte]; exact hv_ver i hin j hj
    · simp only [sec3T4Quad, hin, ↓reduceIte]; by_cases hj1n : j + 1 < n
      · simp only [show j < n by omega, hj1n, ↓reduceIte]; exact hd_hor j hj1n i hi
      · by_cases hjeq : j + 1 = n
        · simp only [show j < n by omega, hj1n, ↓reduceIte]
          change (sec3T4VertBand xDiag n j i).right = t0000.bottom
          rw [show j = n - 1 by omega, hd_right i (by omega) hi]; simp [tile_edges]
        · simp [show ¬ (j < n) by omega, hj1n, tile_edges]
  · simp only [sec3T4Quad, show ¬ (2 * n - 1 < n) by omega, ↓reduceIte]
    split_ifs with hjn <;> first | exact hd_top j hjn | simp [tile_edges]
  · simp only [sec3T4Quad, show ¬ (2 * n - 1 < n) by omega, ↓reduceIte]
    split_ifs with hin <;> first | exact hv_top i hin | simp [tile_edges]

private def reflectIdx (z : ℤ) : ℕ := if 0 ≤ z then z.toNat else (-1 - z).toNat
private theorem reflectIdx_lt {z : ℤ} {m : ℕ} (h1 : -(m : ℤ) ≤ z) (h2 : z < m) :
    reflectIdx z < m := by dsimp [reflectIdx]; split_ifs <;> omega

private def reflectSigned (f : ℕ → ℕ → BicolorTile) (i j : ℤ) : BicolorTile :=
  let t := f (reflectIdx i) (reflectIdx j)
  let tx := if 0 ≤ i then t else reflXTile t
  if 0 ≤ j then tx else reflYTile tx

private theorem reflectSigned_edges (f : ℕ → ℕ → BicolorTile) (i j : ℤ) :
    (reflectSigned f i j).left = (if 0 ≤ i then (f (reflectIdx i) (reflectIdx j)).left
       else (f (reflectIdx i) (reflectIdx j)).right) ∧
    (reflectSigned f i j).right = (if 0 ≤ i then (f (reflectIdx i) (reflectIdx j)).right
       else (f (reflectIdx i) (reflectIdx j)).left) ∧
    (reflectSigned f i j).top = (if 0 ≤ j then (f (reflectIdx i) (reflectIdx j)).top
       else (f (reflectIdx i) (reflectIdx j)).bottom) ∧
    (reflectSigned f i j).bottom = (if 0 ≤ j then (f (reflectIdx i) (reflectIdx j)).bottom
       else (f (reflectIdx i) (reflectIdx j)).top) := by
  dsimp [reflectSigned]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> rfl

private theorem signed_edge_match {m : ℕ} (hm : 1 ≤ m) (eR eL : ℕ → Bool)
    (he : ∀ i, i + 1 < m → eR i = eL (i + 1)) (hEnd : eR (m - 1) = false) (k : ℤ) :
    (if -(m : ℤ) ≤ k ∧ k < m then
      if 0 ≤ k then eR (reflectIdx k) else eL (reflectIdx k) else false) =
    (if -(m : ℤ) ≤ k + 1 ∧ k + 1 < m then
      if 0 ≤ k + 1 then eL (reflectIdx (k + 1)) else eR (reflectIdx (k + 1)) else false) := by
  by_cases hb1 : -(m : ℤ) ≤ k ∧ k < m <;> by_cases hb2 : -(m : ℤ) ≤ k + 1 ∧ k + 1 < m
  · simp only [hb1, hb2, and_self, ↓reduceIte]; by_cases hk0 : 0 ≤ k
    · simp only [hk0, show 0 ≤ k + 1 by omega, ↓reduceIte, reflectIdx,
        show (k + 1).toNat = k.toNat + 1 by omega]; exact he _ (by omega)
    · by_cases hkeq : k = -1
      · subst hkeq; simp [reflectIdx]
      · simp only [hk0, show ¬ (0 ≤ k + 1) by omega, ↓reduceIte, reflectIdx,
          show (-1 - k).toNat = (-1 - (k + 1)).toNat + 1 by omega]; exact (he _ (by omega)).symm
  · have hpos : 0 ≤ k := by omega
    simp only [hb1, hb2, hpos, and_self, ↓reduceIte,
      show reflectIdx k = m - 1 by simp only [reflectIdx, hpos, ↓reduceIte]; omega, hEnd]
  · have hneg : ¬ (0 ≤ k + 1) := by omega
    simp only [hb1, hb2, hneg, and_self, ↓reduceIte,
      show reflectIdx (k + 1) = m - 1 by simp only [reflectIdx, hneg, ↓reduceIte]; omega, hEnd]
  · simp [hb1, hb2]

/-- Lemma 3.1 (`lemma_extending_pi`): for any tileset `S` containing `sec3T4` and closed under
coordinate reflections (such as `sec3T4` and `sec3T7`), any valid `[0, n - 1]^2`-pattern extends
to a globally valid configuration in `wangSubshift S` equal to `t0000` outside `[-2n, 2n - 1]^2`.
-/
theorem sec3T4_white_boundary_extension {S : Set BicolorTile}
    (h4 : (sec3T4 : Set BicolorTile) ⊆ S)
    (hreflX : ∀ t ∈ S, reflXTile t ∈ S) (hreflY : ∀ t ∈ S, reflYTile t ∈ S)
    {n : ℕ} (hn : 1 ≤ n) (x : Zd 2 → BicolorTile) (hx : x ∈ wangSubshift S) :
    ∃ y ∈ wangSubshift S, (∀ q ∈ cubeS 2 n, y q = x q) ∧
      ∀ q : Zd 2, q ∉ cubeQ 2 (2 * n) → y q = t0000 := by
  let m : ℕ := 2 * n
  let inBox : ℤ → ℤ → Prop := fun i j ↦ (-(m : ℤ) ≤ i ∧ i < m) ∧ (-(m : ℤ) ≤ j ∧ j < m)
  let f := sec3T4Quad x n
  let yCell : ℤ → ℤ → BicolorTile := fun i j ↦ if inBox i j then reflectSigned f i j else t0000
  obtain ⟨hq_mem, hq_hor, hq_ver, hq_right, hq_top⟩ := sec3T4Quad_spec h4 hx hn
  refine ⟨fun q ↦ yCell (q 0) (q 1), ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · dsimp [yCell]; split_ifs with hb
    · have hm := hq_mem _ (reflectIdx_lt hb.1.1 hb.1.2) _ (reflectIdx_lt hb.2.1 hb.2.2)
      dsimp [reflectSigned]; split_ifs <;>
        first | exact hm | exact hreflX _ hm | exact hreflY _ hm | exact hreflY _ (hreflX _ hm)
    · exact h4 (Finset.mem_coe.mpr (by decide))
  · dsimp only; rw [show (q + vec2 1 0) 0 = q 0 + 1 by simp, show (q + vec2 1 0) 1 = q 1 by simp]
    generalize q 0 = k; generalize q 1 = l; dsimp [yCell, inBox]
    by_cases hlb : -(m : ℤ) ≤ l ∧ l < m
    · have hm := signed_edge_match (m := m) (by omega)
        (fun i ↦ (f i (reflectIdx l)).right) (fun i ↦ (f i (reflectIdx l)).left)
        (fun i hi ↦ hq_hor i hi _ (reflectIdx_lt hlb.1 hlb.2))
        (hq_right _ (reflectIdx_lt hlb.1 hlb.2)) k
      by_cases hb1 : -(m : ℤ) ≤ k ∧ k < m <;> by_cases hb2 : -(m : ℤ) ≤ k + 1 ∧ k + 1 < m <;>
        simp only [hlb, hb1, hb2, and_self, false_and, ↓reduceIte,
          (reflectSigned_edges f _ _).2.1, (reflectSigned_edges f _ _).1, tile_edges.1] at hm ⊢ <;>
        exact hm
    · simp [hlb, tile_edges]
  · dsimp only; rw [show (q + vec2 0 1) 0 = q 0 by simp, show (q + vec2 0 1) 1 = q 1 + 1 by simp]
    generalize q 0 = k; generalize q 1 = l; dsimp [yCell, inBox]
    by_cases hkb : -(m : ℤ) ≤ k ∧ k < m
    · have hm := signed_edge_match (m := m) (by omega)
        (fun j ↦ (f (reflectIdx k) j).top) (fun j ↦ (f (reflectIdx k) j).bottom)
        (fun j hj ↦ hq_ver _ (reflectIdx_lt hkb.1 hkb.2) j hj)
        (hq_top _ (reflectIdx_lt hkb.1 hkb.2)) l
      by_cases hb1 : -(m : ℤ) ≤ l ∧ l < m <;> by_cases hb2 : -(m : ℤ) ≤ l + 1 ∧ l + 1 < m <;>
        simp only [hkb, hb1, hb2, and_self, and_false, ↓reduceIte,
          (reflectSigned_edges f _ _).2.2.1, (reflectSigned_edges f _ _).2.2.2,
          tile_edges.1] at hm ⊢ <;>
        exact hm
    · simp [hkb, tile_edges]
  · have hqS := mem_cubeS_iff.mp hq; have h0 := hqS 0; have h1 := hqS 1
    have hb : inBox (q 0) (q 1) := by dsimp [inBox, m]; omega
    simp only [yCell, hb, reflectSigned, reflectIdx, show 0 ≤ q 0 by omega, show 0 ≤ q 1 by omega,
      show (q 0).toNat < n by omega, show (q 1).toNat < n by omega, ↓reduceIte, f, sec3T4Quad,
      sec3T4VertBand]; congr 1; funext idx; fin_cases idx <;> simp <;> omega
  · have hnot : ¬ inBox (q 0) (q 1) := fun hb ↦ hq <| mem_cubeQ_iff.mpr fun idx ↦ by
      fin_cases idx <;> dsimp [inBox, m] at hb <;> simp <;> omega
    simp [yCell, hnot]

private theorem isMixing_of_cubeQ_extension {S : Set BicolorTile}
    (hext : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ wangSubshift S, ∃ y ∈ wangSubshift S,
      (∀ q ∈ cubeS 2 n, y q = x q) ∧ ∀ q : Zd 2, q ∉ cubeQ 2 (2 * n) → y q = t0000) :
    IsMixing (wangSubshift S) := by
  refine isMixing_of_cubeS_independent fun n hn ↦ ⟨4 * n + 1, fun p hp ↦ ?_⟩
  rw [zdDist_zero_le_iff] at hp
  refine areIndependent_cubeS_of_disjoint_support (R := (cubeQ 2 (2 * n) : Set (Zd 2)))
    (fun q hq ↦ mem_cubeQ_iff.mpr fun i ↦ by
      have h := mem_cubeS_iff.mp (Finset.mem_coe.mp hq) i; omega)
    (Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
      have h1 := mem_cubeQ_iff.mp (Finset.mem_coe.mp hq1)
      have h2 := mem_cubeQ_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hq2))
      have h10 := h1 0; have h11 := h1 1; have h20 := h2 0; have h21 := h2 1
      rw [Pi.sub_apply] at h20 h21; omega)
    (hext hn)

/-- The Wang subshift induced by `sec3T4` is mixing. -/
theorem isMixing_sec3T4 : IsMixing (wangSubshift (sec3T4 : Set BicolorTile)) :=
  isMixing_of_cubeQ_extension fun hn x hx ↦ sec3T4_white_boundary_extension Subset.rfl
    (fun _ ht ↦ reflXTile_mem_sec3T4 (Finset.mem_coe.mp ht))
    (fun _ ht ↦ reflYTile_mem_sec3T4 (Finset.mem_coe.mp ht)) hn x hx

/-- The Wang subshift induced by `sec3T7` is mixing. -/
theorem isMixing_sec3T7 : IsMixing (wangSubshift (sec3T7 : Set BicolorTile)) :=
  isMixing_of_cubeQ_extension fun hn x hx ↦ sec3T4_white_boundary_extension
    (Finset.coe_subset.mpr sec3T4_subset_sec3T7)
    (fun _ ht ↦ reflXTile_mem_sec3T7 (Finset.mem_coe.mp ht))
    (fun _ ht ↦ reflYTile_mem_sec3T7 (Finset.mem_coe.mp ht)) hn x hx

/-! ### Second case: missing corners (`sec3T1`, `sec3T3`, and `sec3T2 ⊆ T`, Lemmas 3.2–3.3) -/

private def NoAdjTrue (u : ℤ → Bool) : Prop := ∀ i : ℤ, ¬(u i = true ∧ u (i + 1) = true)
private def HasSupportIn (u : ℤ → Bool) (L R : ℤ) : Prop :=
  (∀ k < L, u k = false) ∧ (∀ k, R ≤ k → u k = false)

private theorem sec3T3_noAdjTrue_bottom {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec3T3 : Set BicolorTile)) (l : ℤ) :
    NoAdjTrue fun k ↦ (x (vec2 k l)).bottom := by
  have heq : ∀ t ∈ sec3T3, t.bottom = true → t = t0011 := fun t ht hb ↦ by
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht hb <;> decide
  intro i ⟨hb1, hb2⟩; have hH := hx.2.1 (vec2 i l)
  rw [vec2_step_x, heq _ (Finset.mem_coe.mp (hx.1 _)) hb1,
    heq _ (Finset.mem_coe.mp (hx.1 _)) hb2] at hH; simp [tile_edges] at hH

private theorem sec3T3_noAdjTrue_top {x : Zd 2 → BicolorTile}
    (hx : x ∈ wangSubshift (sec3T3 : Set BicolorTile)) (l : ℤ) :
    NoAdjTrue fun k ↦ (x (vec2 k l)).top := fun i ⟨ht1, ht2⟩ ↦ by
  have hv1 := hx.2.2 (vec2 i l); have hv2 := hx.2.2 (vec2 (i + 1) l)
  rw [vec2_step_y] at hv1 hv2
  exact sec3T3_noAdjTrue_bottom hx (l + 1) i ⟨hv1.symm.trans ht1, hv2.symm.trans ht2⟩

private def stairsRow (u : ℤ → Bool) (kmax k : ℤ) : BicolorTile :=
  if k < kmax then
    if u k then (if u (k + 1) then t0101 else t0011) else if u (k - 1) then t1100 else t0000
  else if k = kmax then t0011 else t1010

private noncomputable def stairsStep (u : ℤ → Bool) (L R : ℤ) :
    (ℤ → BicolorTile) × (ℤ → Bool) := by
  classical
  let S := (Finset.Ico L R).filter (fun k ↦ u k = true)
  exact if hne : S.Nonempty then let row := stairsRow u (S.max' hne); (row, fun k ↦ (row k).top)
    else (fun _ ↦ t0000, fun _ ↦ false)

private theorem stairsRow_spec {u : ℤ → Bool} {L R kmax : ℤ}
    (hsupp : HasSupportIn u L R) (hkm_u : u kmax = true) (hkm_R : kmax < R)
    (hkm_gt : ∀ k : ℤ, kmax < k → u k = false) :
    (∀ k : ℤ, stairsRow u kmax k ∈ sec3T2) ∧ (NoAdjTrue u → ∀ k : ℤ, stairsRow u kmax k ∈ sec3T1) ∧
    (∀ k : ℤ, (stairsRow u kmax k).bottom = u k) ∧
    (∀ k : ℤ, (stairsRow u kmax k).right = (stairsRow u kmax (k + 1)).left) ∧
    HasSupportIn (fun k ↦ (stairsRow u kmax k).top) L (R - 1) ∧
    (NoAdjTrue u → NoAdjTrue fun k ↦ (stairsRow u kmax k).top) := by
  refine ⟨fun k ↦ by dsimp [stairsRow]; split_ifs <;> decide,
    fun hadj k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩,
    fun hadj k ⟨ht1, ht2⟩ ↦ ?_⟩
  · dsimp [stairsRow]; split_ifs with _ b c
    · exact absurd ⟨b, c⟩ (hadj k)
    all_goals decide
  · dsimp [stairsRow]; split_ifs with _ huk _ _ hk2
    · simp [tile_edges, huk]
    · simp [tile_edges, huk]
    · simp [tile_edges, Bool.eq_false_iff.mpr huk]
    · simp [tile_edges, Bool.eq_false_iff.mpr huk]
    · simp [tile_edges, hk2, hkm_u]
    · simp [tile_edges, hkm_gt k (by omega)]
  · dsimp [stairsRow]; by_cases hk1 : k + 1 < kmax
    · simp only [show k < kmax by omega, hk1, ↓reduceIte, show k + 1 - 1 = k by ring]
      by_cases huk : u k = true <;> simp only [huk, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> simp [tile_edges]
    · by_cases hk_eq : k + 1 = kmax
      · simp only [show k < kmax by omega, hk_eq, lt_irrefl, ↓reduceIte]
        split_ifs <;> simp [tile_edges]
      · by_cases hkm : k = kmax
        · simp [hkm, show ¬ (kmax + 1 < kmax) by omega, show kmax + 1 ≠ kmax by omega, tile_edges]
        · simp [show ¬ (k < kmax) by omega, hkm, hk1, hk_eq, tile_edges]
  · dsimp [stairsRow]; rw [hsupp.1 k hk, hsupp.1 (k - 1) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [tile_edges]
  · dsimp [stairsRow]; split_ifs <;> first | omega | simp [tile_edges]
  · have htop : ∀ m, (stairsRow u kmax m).top = true → ¬ (u m = true) ∧ u (m - 1) = true :=
      fun m hm ↦ by
        dsimp [stairsRow] at hm; split_ifs at hm with a b c d <;> simp [tile_edges] at hm
        · exact absurd ⟨b, c⟩ (hadj m)
        · exact ⟨b, d⟩
    have h1 := htop k ht1; have h2 := htop (k + 1) ht2
    rw [show u (k + 1 - 1) = u k by congr 1; ring] at h2; exact h1.1 h2.2

private theorem stairsStep_spec {u : ℤ → Bool} {L R : ℤ} (hsupp : HasSupportIn u L R) :
    (∀ k : ℤ, (stairsStep u L R).1 k ∈ sec3T2) ∧
    (NoAdjTrue u → ∀ k : ℤ, (stairsStep u L R).1 k ∈ sec3T1) ∧
    (∀ k : ℤ, ((stairsStep u L R).1 k).bottom = u k) ∧
    (∀ k : ℤ, ((stairsStep u L R).1 k).top = (stairsStep u L R).2 k) ∧
    (∀ k : ℤ, ((stairsStep u L R).1 k).right = ((stairsStep u L R).1 (k + 1)).left) ∧
    HasSupportIn (stairsStep u L R).2 L (R - 1) ∧
    (NoAdjTrue u → NoAdjTrue (stairsStep u L R).2) := by
  classical
  dsimp only [stairsStep]; split_ifs with hne
  · set S := (Finset.Ico L R).filter (fun k ↦ u k = true)
    have hmem := Finset.max'_mem S hne
    have hkm_bounds := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1
    have hkm_gt : ∀ k : ℤ, S.max' hne < k → u k = false := fun k hk ↦ by
      by_contra hne_f; have hut : u k = true := Bool.not_eq_false _ |>.mp hne_f
      have hkR : k < R := by by_contra hge; exact absurd (hsupp.2 k (by omega)) (by simp [hut])
      have := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hkR⟩, hut⟩)
      omega
    obtain ⟨a, b, c, d, e, f⟩ :=
      stairsRow_spec hsupp (Finset.mem_filter.mp hmem).2 hkm_bounds.2 hkm_gt
    exact ⟨a, b, c, fun _ ↦ rfl, d, e, f⟩
  · have hall : ∀ k : ℤ, u k = false := fun k ↦ by
      by_cases hkL : k < L
      · exact hsupp.1 k hkL
      · by_cases hkR : R ≤ k
        · exact hsupp.2 k hkR
        · by_contra hne_f; exact hne ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Bool.not_eq_false _ |>.mp hne_f⟩⟩
    exact ⟨fun _ ↦ by dsimp; decide, fun _ _ ↦ by dsimp; decide,
      fun k ↦ by simp [hall k, tile_edges], fun _ ↦ by simp [tile_edges], fun _ ↦ rfl,
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ _ ⟨h, _⟩ ↦ by cases h⟩

private noncomputable def stairsIter (u₀ : ℤ → Bool) (n : ℕ) : ℕ → ℤ → Bool
  | 0 => u₀ | r + 1 => (stairsStep (stairsIter u₀ n r) 0 ((n : ℤ) - r)).2
private theorem stairsIter_inv {u₀ : ℤ → Bool} {n : ℕ} (hsupp : HasSupportIn u₀ 0 n) (r : ℕ) :
    HasSupportIn (stairsIter u₀ n r) 0 ((n : ℤ) - r) := by
  induction r with | zero => simpa [stairsIter] using hsupp | succ r ihr => ?_
  have hs := (stairsStep_spec ihr).2.2.2.2.2.1
  rwa [show (n : ℤ) - (r : ℤ) - 1 = (n : ℤ) - ((r + 1 : ℕ) : ℤ) by push_cast; ring] at hs
private theorem stairsIter_adj {u₀ : ℤ → Bool} {n : ℕ} (hsupp : HasSupportIn u₀ 0 n)
    (hadj : NoAdjTrue u₀) (r : ℕ) : NoAdjTrue (stairsIter u₀ n r) := by
  induction r with | zero => exact hadj | succ r ihr =>
    exact (stairsStep_spec (stairsIter_inv hsupp r)).2.2.2.2.2.2 ihr
private theorem stairsIter_zero {u₀ : ℤ → Bool} {n : ℕ} (hsupp : HasSupportIn u₀ 0 n) (k : ℤ) :
    stairsIter u₀ n n k = false :=
  if hk : k < 0 then (stairsIter_inv hsupp n).1 k hk else (stairsIter_inv hsupp n).2 k (by omega)

private noncomputable def stairsBand (u₀ : ℤ → Bool) (n : ℕ) (k l : ℤ) : BicolorTile :=
  if 0 ≤ l ∧ l < n then (stairsStep (stairsIter u₀ n l.toNat) 0 ((n : ℤ) - l.toNat)).1 k
  else t0000

private theorem stairsBand_spec {u₀ : ℤ → Bool} {n : ℕ} (hsupp : HasSupportIn u₀ 0 n) :
    (∀ k l : ℤ, stairsBand u₀ n k l ∈ sec3T2) ∧
    (NoAdjTrue u₀ → ∀ k l : ℤ, stairsBand u₀ n k l ∈ sec3T1) ∧
    (∀ k l : ℤ, (stairsBand u₀ n k l).right = (stairsBand u₀ n (k + 1) l).left) ∧
    (∀ k l : ℤ, 0 ≤ l → (stairsBand u₀ n k l).top = (stairsBand u₀ n k (l + 1)).bottom) ∧
    (1 ≤ n → ∀ k : ℤ, (stairsBand u₀ n k 0).bottom = u₀ k) ∧
    (∀ k l : ℤ, l < 0 ∨ (n : ℤ) ≤ l → stairsBand u₀ n k l = t0000) := by
  refine ⟨fun k l ↦ ?_, fun hadj k l ↦ ?_, fun k l ↦ ?_, fun k l hl ↦ ?_, fun hn k ↦ ?_,
    fun k l hl ↦ by simp [stairsBand, show ¬ (0 ≤ l ∧ l < n) by omega]⟩
  · dsimp [stairsBand]; split_ifs <;>
      first | exact (stairsStep_spec (stairsIter_inv hsupp _)).1 k | decide
  · dsimp [stairsBand]; split_ifs <;>
      first | exact (stairsStep_spec (stairsIter_inv hsupp _)).2.1 (stairsIter_adj hsupp hadj _) k |
        decide
  · dsimp [stairsBand]; split_ifs <;>
      first | exact (stairsStep_spec (stairsIter_inv hsupp _)).2.2.2.2.1 k | rfl
  · by_cases hl1 : l < n
    · by_cases hl2 : l + 1 < n
      · simp only [stairsBand, hl, hl1, show 0 ≤ l + 1 by omega, hl2, and_self, ↓reduceIte]
        rw [(stairsStep_spec (stairsIter_inv hsupp l.toNat)).2.2.2.1 k,
          (stairsStep_spec (stairsIter_inv hsupp (l + 1).toNat)).2.2.1 k,
          show (l + 1).toNat = l.toNat + 1 by omega]; rfl
      · simp only [stairsBand, hl, hl1, show ¬ (0 ≤ l + 1 ∧ l + 1 < n) by omega, and_self,
          ↓reduceIte, tile_edges.1]
        rw [(stairsStep_spec (stairsIter_inv hsupp l.toNat)).2.2.2.1 k,
          show l.toNat = n - 1 by omega]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact stairsIter_zero hsupp k
    · simp [stairsBand, show ¬ (0 ≤ l ∧ l < n) by omega, show ¬ (0 ≤ l + 1 ∧ l + 1 < n) by omega,
        tile_edges]
  · rw [stairsBand, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_refl 0, by omega⟩),
      Int.toNat_zero, Nat.cast_zero, sub_zero]; exact (stairsStep_spec hsupp).2.2.1 k

private def stripTopU (x : Zd 2 → BicolorTile) (n : ℕ) (i : ℤ) : Bool :=
  if 0 ≤ i ∧ i < n then (x (vec2 i ((n : ℤ) - 1))).top else false
private def stripBotU (x : Zd 2 → BicolorTile) (n : ℕ) (i : ℤ) : Bool :=
  if 0 ≤ i ∧ i < n then (x (vec2 ((n : ℤ) - 1 - i) 0)).bottom else false

private noncomputable def horizStripCell (x : Zd 2 → BicolorTile) (n : ℕ) (k l : ℤ) :
    BicolorTile :=
  if 0 ≤ l ∧ l < n then
    if k < 0 then if (x (vec2 0 l)).left then t1010 else t0000
    else if k < n then x (vec2 k l)
    else if (x (vec2 ((n : ℤ) - 1) l)).right then t1010 else t0000
  else if n ≤ l then stairsBand (stripTopU x n) n k (l - n)
  else rot180Tile (stairsBand (stripBotU x n) n ((n : ℤ) - 1 - k) (-1 - l))

private theorem horizStripExtend_spec {T : Set BicolorTile}
    (h1 : (sec3T1 : Set BicolorTile) ⊆ T)
    (h2_or_3 : (sec3T2 : Set BicolorTile) ⊆ T ∨ T ⊆ (sec3T3 : Set BicolorTile))
    {x : Zd 2 → BicolorTile} (hx : x ∈ wangSubshift T) {n : ℕ} (hn : 1 ≤ n) :
    (fun q : Zd 2 ↦ horizStripCell x n (q 0) (q 1)) ∈ wangSubshift T ∧
    (∀ q ∈ cubeS 2 n, horizStripCell x n (q 0) (q 1) = x q) ∧
    ∀ q : Zd 2, q 1 < -(n : ℤ) ∨ 2 * (n : ℤ) ≤ q 1 → horizStripCell x n (q 0) (q 1) = t0000 := by
  have huTop : HasSupportIn (stripTopU x n) 0 n :=
    ⟨fun k _ ↦ by simp [stripTopU, show ¬ (0 ≤ k) by omega],
     fun k _ ↦ by simp [stripTopU, show ¬ (k < n) by omega]⟩
  have huBot : HasSupportIn (stripBotU x n) 0 n :=
    ⟨fun k _ ↦ by simp [stripBotU, show ¬ (0 ≤ k) by omega],
     fun k _ ↦ by simp [stripBotU, show ¬ (k < n) by omega]⟩
  obtain ⟨ht_2, ht_1, ht_hor, ht_ver, ht_bot, ht_out⟩ := stairsBand_spec huTop
  obtain ⟨hb_2, hb_1, hb_hor, hb_ver, hb_bot, hb_out⟩ := stairsBand_spec huBot
  have h_adj : T ⊆ (sec3T3 : Set BicolorTile) →
      NoAdjTrue (stripTopU x n) ∧ NoAdjTrue (stripBotU x n) := fun h3 ↦ by
    have hx3 := hx.mono h3; refine ⟨fun i ⟨h1', h2'⟩ ↦ ?_, fun i ⟨h1', h2'⟩ ↦ ?_⟩
    · dsimp [stripTopU] at h1' h2'; split_ifs at h1' h2'
      exact sec3T3_noAdjTrue_top hx3 ((n : ℤ) - 1) i ⟨h1', h2'⟩
    · dsimp [stripBotU] at h1' h2'; split_ifs at h1' h2'
      rw [show (n : ℤ) - 1 - i = ((n : ℤ) - 1 - (i + 1)) + 1 by ring] at h1'
      exact sec3T3_noAdjTrue_bottom hx3 0 ((n : ℤ) - 1 - (i + 1)) ⟨h2', h1'⟩
  refine ⟨⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · dsimp only [horizStripCell]; split_ifs <;>
      first | exact hx.1 _ | exact h1 (Finset.mem_coe.mpr (by decide)) |
        exact h2_or_3.elim (fun h2 ↦ h2 (Finset.mem_coe.mpr (ht_2 _ _)))
          (fun h3 ↦ h1 (Finset.mem_coe.mpr (ht_1 (h_adj h3).1 _ _))) |
        exact h2_or_3.elim (fun h2 ↦ h2 (Finset.mem_coe.mpr (rot180Tile_mem_sec3T2 (hb_2 _ _))))
          (fun h3 ↦ h1 (Finset.mem_coe.mpr (rot180Tile_mem_sec3T1 (hb_1 (h_adj h3).2 _ _))))
  · dsimp only; rw [show (q + vec2 1 0) 0 = q 0 + 1 by simp, show (q + vec2 1 0) 1 = q 1 by simp]
    generalize q 0 = k; generalize q 1 = l; dsimp only [horizStripCell]
    by_cases hl1 : 0 ≤ l ∧ l < n
    · simp only [hl1, and_self, ↓reduceIte]; by_cases hk0 : k < 0
      · by_cases hk1 : k + 1 < 0
        · simp only [hk0, hk1, ↓reduceIte]; split_ifs <;> rfl
        · simp only [hk0, show k + 1 = 0 by omega, lt_irrefl, show (0 : ℤ) < n by omega, ↓reduceIte]
          split_ifs with h <;> simp [h, tile_edges]
      · by_cases hk1 : k + 1 < n
        · simp only [hk0, show k < n by omega, show ¬ (k + 1 < 0) by omega, hk1, ↓reduceIte]
          have h := hx.2.1 (vec2 k l); rw [vec2_step_x] at h; exact h
        · by_cases hkn : k < n
          · rw [show k = (n : ℤ) - 1 by omega]
            simp only [show ¬ ((n : ℤ) - 1 < 0) by omega, show (n : ℤ) - 1 < n by omega,
              show ¬ ((n : ℤ) - 1 + 1 < 0) by omega, show ¬ ((n : ℤ) - 1 + 1 < n) by omega,
              ↓reduceIte]; split_ifs with h <;> simp [h, tile_edges]
          · simp only [hk0, hkn, show ¬ (k + 1 < 0) by omega, hk1, ↓reduceIte]; split_ifs <;> rfl
    · by_cases hl2 : (n : ℤ) ≤ l
      · simp only [hl1, hl2, ↓reduceIte]; exact ht_hor k (l - n)
      · simp only [hl1, hl2, ↓reduceIte, (rot180Tile_edges _).2.2.1, (rot180Tile_edges _).1,
          show (n : ℤ) - 1 - k = ((n : ℤ) - 1 - (k + 1)) + 1 by ring]; exact (hb_hor _ _).symm
  · dsimp only; rw [show (q + vec2 0 1) 0 = q 0 by simp, show (q + vec2 0 1) 1 = q 1 + 1 by simp]
    generalize q 0 = k; generalize q 1 = l; dsimp only [horizStripCell]
    by_cases hl1 : 0 ≤ l ∧ l < n
    · by_cases hl1' : 0 ≤ l + 1 ∧ l + 1 < n
      · simp only [hl1, hl1', and_self, ↓reduceIte]; by_cases hk0 : k < 0
        · simp only [hk0, ↓reduceIte]; split_ifs <;> rfl
        · by_cases hkn : k < n
          · simp only [hk0, hkn, ↓reduceIte]
            have h := hx.2.2 (vec2 k l); rw [vec2_step_y] at h; exact h
          · simp only [hk0, hkn, ↓reduceIte]; split_ifs <;> rfl
      · rw [show l + 1 = n by omega, show l = (n : ℤ) - 1 by omega]
        simp only [show 0 ≤ (n : ℤ) - 1 ∧ (n : ℤ) - 1 < n by omega, lt_irrefl, and_false, le_refl,
          sub_self, and_self, ↓reduceIte]; rw [ht_bot hn k, stripTopU]
        by_cases hk0 : k < 0
        · simp only [hk0, show ¬ (0 ≤ k ∧ k < n) by omega, ↓reduceIte]
          split_ifs <;> simp [tile_edges]
        · by_cases hkn : k < n
          · simp [hk0, hkn, show 0 ≤ k ∧ k < n by omega]
          · simp only [hk0, hkn, and_false, ↓reduceIte]; split_ifs <;> simp [tile_edges]
    · by_cases hl2 : (n : ℤ) ≤ l
      · simp only [hl1, hl2, show ¬ (0 ≤ l + 1 ∧ l + 1 < n) by omega,
          show (n : ℤ) ≤ l + 1 by omega, ↓reduceIte, show l + 1 - n = (l - n) + 1 by ring]
        exact ht_ver k (l - n) (by omega)
      · by_cases hl1' : 0 ≤ l + 1 ∧ l + 1 < n
        · rw [show l + 1 = 0 by omega, show l = -1 by omega]
          simp only [show ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < n) by omega,
            show ¬ ((n : ℤ) ≤ -1) by omega, show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < n by omega, and_self,
            ↓reduceIte, (rot180Tile_edges _).2.1, show (-1 - (-1 : ℤ)) = 0 by ring]
          rw [hb_bot hn, stripBotU]
          by_cases hk0 : k < 0
          · simp only [hk0, show ¬ (0 ≤ (n : ℤ) - 1 - k ∧ (n : ℤ) - 1 - k < n) by omega, ↓reduceIte]
            split_ifs <;> simp [tile_edges]
          · by_cases hkn : k < n
            · simp only [hk0, hkn, ↓reduceIte,
                show 0 ≤ (n : ℤ) - 1 - k ∧ (n : ℤ) - 1 - k < n by omega, and_self,
                show (n : ℤ) - 1 - ((n : ℤ) - 1 - k) = k by ring]
            · simp only [hk0, hkn, ↓reduceIte,
                show ¬ (0 ≤ (n : ℤ) - 1 - k ∧ (n : ℤ) - 1 - k < n) by omega]
              split_ifs <;> simp [tile_edges]
        · simp only [hl1, hl2, hl1', show ¬ ((n : ℤ) ≤ l + 1) by omega, ↓reduceIte,
            (rot180Tile_edges _).2.1, (rot180Tile_edges _).2.2.2,
            show -1 - l = (-1 - (l + 1)) + 1 by ring]
          exact (hb_ver ((n : ℤ) - 1 - k) (-1 - (l + 1)) (by omega)).symm
  · have hqS := mem_cubeS_iff.mp hq; have h0 := hqS 0; have h1 := hqS 1
    simp only [horizStripCell, h1.1, h1.2, show ¬ (q 0 < 0) by omega, h0.2, and_self, ↓reduceIte]
    congr 1; funext idx; fin_cases idx <;> simp
  · dsimp only [horizStripCell]; by_cases hl1 : 0 ≤ q 1 ∧ q 1 < n
    · omega
    · simp only [hl1, ↓reduceIte]; split_ifs with hl2
      · exact ht_out _ _ (Or.inr (by omega))
      · rw [hb_out ((n : ℤ) - 1 - q 0) (-1 - q 1) (Or.inr (by omega)), rot180Tile_t0000]

private def diagC1 (uTop uRight : ℤ → Bool) (n : ℕ) (k l : ℤ) : Prop :=
  (∃ i : ℤ, 0 ≤ i ∧ i < n ∧ uTop i = true ∧ (n : ℤ) ≤ l ∧ k - l = i - n) ∨
  (∃ j : ℤ, 0 ≤ j ∧ j < n ∧ uRight j = true ∧ j + 1 ≤ l ∧ k - l = 2 * (n : ℤ) - 2 * j - 1)
private def diagC2 (uTop uRight : ℤ → Bool) (n : ℕ) (k l : ℤ) : Prop :=
  (∃ i : ℤ, 0 ≤ i ∧ i < n ∧ uTop i = true ∧ (n : ℤ) ≤ l ∧ k - l = i + 1 - n) ∨
  (∃ j : ℤ, 0 ≤ j ∧ j < n ∧ uRight j = true ∧ j ≤ l ∧ k - l = 2 * (n : ℤ) - 2 * j)
private def diagC3 (uRight : ℤ → Bool) (n : ℕ) (k l : ℤ) : Prop :=
  ∃ j : ℤ, 0 ≤ j ∧ j < n ∧ uRight j = true ∧ l = j ∧ (n : ℤ) ≤ k ∧ k < 2 * (n : ℤ) - j

private noncomputable def diagTopRight (uTop uRight : ℤ → Bool) (n : ℕ) (k l : ℤ) :
    BicolorTile := by
  classical
  exact if diagC1 uTop uRight n k l then t0011 else if diagC2 uTop uRight n k l then t1100
    else if diagC3 uRight n k l then t1010 else t0000

private theorem diagTopRight_spec {uTop uRight : ℤ → Bool} (hadj : NoAdjTrue uTop) {n : ℕ} :
    (∀ k l : ℤ, diagTopRight uTop uRight n k l ∈ sec3T1) ∧
    (∀ k l : ℤ, 0 ≤ k → 0 ≤ l → ¬ (k < n ∧ l < n) → ¬ (k + 1 < n ∧ l < n) →
      (diagTopRight uTop uRight n k l).right = (diagTopRight uTop uRight n (k + 1) l).left) ∧
    (∀ k l : ℤ, 0 ≤ k → 0 ≤ l → ¬ (k < n ∧ l < n) → ¬ (k < n ∧ l + 1 < n) →
      (diagTopRight uTop uRight n k l).top = (diagTopRight uTop uRight n k (l + 1)).bottom) ∧
    (∀ i : ℤ, 0 ≤ i → i < n → (diagTopRight uTop uRight n i n).bottom = uTop i) ∧
    (∀ j : ℤ, 0 ≤ j → j < n → (diagTopRight uTop uRight n n j).left = uRight j) ∧
    (∀ l : ℤ, 0 ≤ l → (diagTopRight uTop uRight n 0 l).left = false) ∧
    (∀ k : ℤ, 0 ≤ k → (diagTopRight uTop uRight n k 0).bottom = false) ∧
    (∀ k l : ℤ, 2 * (n : ℤ) < (k - l).natAbs → diagTopRight uTop uRight n k l = t0000) := by
  classical
  have h12 : ∀ {k l}, diagC1 uTop uRight n k l → ¬ diagC2 uTop uRight n k l := by
    rintro k l (⟨i₁, _, _, h1, _, _⟩ | ⟨_, _, _, _, _, _⟩)
      (⟨i₂, _, _, h2, _, _⟩ | ⟨_, _, _, _, _, _⟩)
    · exact hadj i₂ ⟨h2, (show i₁ = i₂ + 1 by omega) ▸ h1⟩
    all_goals omega
  have h3_excl : ∀ {k l}, (diagC1 uTop uRight n k l ∨ diagC2 uTop uRight n k l) →
      ¬ diagC3 uRight n k l := by
    rintro k l ((⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩) |
      (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩)) ⟨_, _, _, _, _, _, _⟩ <;> omega
  have hbot : ∀ k l, (diagTopRight uTop uRight n k l).bottom = true ↔ diagC1 uTop uRight n k l :=
    fun k l ↦ by dsimp [diagTopRight]; split_ifs <;> simp [tile_edges, *]
  have htop : ∀ k l, (diagTopRight uTop uRight n k l).top = true ↔ diagC2 uTop uRight n k l :=
    fun k l ↦ by
      dsimp [diagTopRight]; by_cases c1 : diagC1 uTop uRight n k l
      · simp [c1, tile_edges, fun h ↦ h12 c1 h]
      · split_ifs <;> simp [tile_edges, *]
  have hright : ∀ k l, (diagTopRight uTop uRight n k l).right = true ↔
      diagC1 uTop uRight n k l ∨ diagC3 uRight n k l := fun k l ↦ by
    dsimp [diagTopRight]; by_cases c1 : diagC1 uTop uRight n k l
    · simp [c1, tile_edges]
    · by_cases c2 : diagC2 uTop uRight n k l
      · simp [c1, c2, tile_edges, fun h ↦ h3_excl (Or.inr c2) h]
      · split_ifs <;> simp [tile_edges, *]
  have hleft : ∀ k l, (diagTopRight uTop uRight n k l).left = true ↔
      diagC2 uTop uRight n k l ∨ diagC3 uRight n k l := fun k l ↦ by
    dsimp [diagTopRight]; by_cases c1 : diagC1 uTop uRight n k l
    · simp [c1, tile_edges, fun h ↦ h12 c1 h, fun h ↦ h3_excl (Or.inl c1) h]
    · split_ifs <;> simp [tile_edges, *]
  refine ⟨fun k l ↦ by dsimp [diagTopRight]; split_ifs <;> decide,
    fun k l hk hl hnot1 hnot2 ↦ ?_, fun k l hk hl hnot1 hnot2 ↦ ?_,
    fun i hi1 hi2 ↦ ?_, fun j hj1 hj2 ↦ ?_, fun l hl ↦ ?_, fun k hk ↦ ?_, fun k l hd ↦ ?_⟩
  · rw [Bool.eq_iff_iff, hright, hleft]; refine ⟨?_, ?_⟩
    · rintro ((⟨i, _, _, _, _, _⟩ | ⟨j, _, _, _, _, _⟩) | ⟨j, _, _, _, _, _, _⟩)
      · exact Or.inl (Or.inl ⟨i, by omega, by omega, ‹_›, by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨j, by omega, by omega, ‹_›, by omega, by omega⟩)
      · by_cases hlt : k + 1 < 2 * (n : ℤ) - j
        · exact Or.inr ⟨j, by omega, by omega, ‹_›, ‹_›, by omega, hlt⟩
        · exact Or.inl (Or.inr ⟨j, by omega, by omega, ‹_›, by omega, by omega⟩)
    · rintro ((⟨i, _, _, _, _, _⟩ | ⟨j, _, _, _, _, _⟩) | ⟨j, _, _, _, _, _, _⟩)
      · exact Or.inl (Or.inl ⟨i, by omega, by omega, ‹_›, by omega, by omega⟩)
      · by_cases hleq : l = j
        · exact Or.inr ⟨j, by omega, by omega, ‹_›, hleq, by omega, by omega⟩
        · exact Or.inl (Or.inr ⟨j, by omega, by omega, ‹_›, by omega, by omega⟩)
      · exact Or.inr ⟨j, by omega, by omega, ‹_›, ‹_›, by omega, by omega⟩
  · rw [Bool.eq_iff_iff, htop, hbot]; refine ⟨?_, ?_⟩
    · rintro (⟨i, _, _, _, _, _⟩ | ⟨j, _, _, _, _, _⟩)
      · exact Or.inl ⟨i, by omega, by omega, ‹_›, by omega, by omega⟩
      · exact Or.inr ⟨j, by omega, by omega, ‹_›, by omega, by omega⟩
    · rintro (⟨i, _, _, _, _, _⟩ | ⟨j, _, _, _, _, _⟩)
      · by_cases hleq : l + 1 = n
        · omega
        · exact Or.inl ⟨i, by omega, by omega, ‹_›, by omega, by omega⟩
      · exact Or.inr ⟨j, by omega, by omega, ‹_›, by omega, by omega⟩
  · rw [Bool.eq_iff_iff, hbot]; exact ⟨fun h ↦ by
      rcases h with ⟨i', _, _, h', _, _⟩ | ⟨_, _, _, _, _, _⟩
      · exact (show i' = i by omega) ▸ h'
      · omega, fun hut ↦ Or.inl ⟨i, hi1, hi2, hut, le_refl _, by ring⟩⟩
  · rw [Bool.eq_iff_iff, hleft]; exact ⟨fun h ↦ by
      rcases h with (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩) | ⟨j', _, _, hur', hjeq, _, _⟩ <;>
        first | omega | exact hjeq ▸ hur',
      fun hur ↦ Or.inr ⟨j, hj1, hj2, hur, rfl, le_refl _, by omega⟩⟩
  · rw [Bool.eq_false_iff]; intro h; rcases (hleft 0 l).mp h with
      (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩) | ⟨_, _, _, _, _, _, _⟩ <;> omega
  · rw [Bool.eq_false_iff]; intro h; rcases (hbot k 0).mp h with
      ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega
  · have hd' : (2 * n : ℤ) < ((k - l).natAbs : ℤ) := by exact_mod_cast hd
    rw [Int.natCast_natAbs, lt_abs] at hd'; dsimp [diagTopRight]; split_ifs with c1 c2 c3
    · rcases c1 with ⟨i, hi0, hin, _, _, hkl⟩ | ⟨j, hj0, hjn, _, _, hkl⟩ <;> omega
    · rcases c2 with ⟨i, hi0, hin, _, _, hkl⟩ | ⟨j, hj0, hjn, _, _, hkl⟩ <;> omega
    · rcases c3 with ⟨j, hj0, hjn, _, hlj, hnk, hkn⟩; omega
    · rfl

private def diagTopU (x : Zd 2 → BicolorTile) (n : ℕ) (i : ℤ) : Bool :=
  (x (vec2 i ((n : ℤ) - 1))).top
private def diagRightU (x : Zd 2 → BicolorTile) (n : ℕ) (j : ℤ) : Bool :=
  (x (vec2 ((n : ℤ) - 1) j)).right
private def diagBotU (x : Zd 2 → BicolorTile) (n : ℕ) (i : ℤ) : Bool :=
  (x (vec2 ((n : ℤ) - 1 - i) 0)).bottom
private def diagLeftU (x : Zd 2 → BicolorTile) (n : ℕ) (j : ℤ) : Bool :=
  (x (vec2 0 ((n : ℤ) - 1 - j))).left

private noncomputable def diagStripCell (x : Zd 2 → BicolorTile) (n : ℕ) (k l : ℤ) : BicolorTile :=
  if 0 ≤ k ∧ k < n ∧ 0 ≤ l ∧ l < n then x (vec2 k l)
  else if 0 ≤ k ∧ 0 ≤ l then diagTopRight (diagTopU x n) (diagRightU x n) n k l
  else if k < n ∧ l < n then
    rot180Tile (diagTopRight (diagBotU x n) (diagLeftU x n) n ((n : ℤ) - 1 - k) ((n : ℤ) - 1 - l))
  else t0000

private theorem diagStripCell_in {x : Zd 2 → BicolorTile} {n : ℕ} {k l : ℤ}
    (hk : 0 ≤ k ∧ k < n) (hl : 0 ≤ l ∧ l < n) : diagStripCell x n k l = x (vec2 k l) := by
  simp only [diagStripCell, hk.1, hk.2, hl.1, hl.2, and_self, ↓reduceIte]
private theorem diagStripCell_tr {x : Zd 2 → BicolorTile} {n : ℕ} {k l : ℤ}
    (hkl : 0 ≤ k ∧ 0 ≤ l) (hnot : ¬ (k < n ∧ l < n)) :
    diagStripCell x n k l = diagTopRight (diagTopU x n) (diagRightU x n) n k l := by
  simp only [diagStripCell]; split_ifs <;> first | omega | rfl
private theorem diagStripCell_bl {x : Zd 2 → BicolorTile} {n : ℕ} {k l : ℤ}
    (hkl : k < n ∧ l < n) (hnot : ¬ (0 ≤ k ∧ 0 ≤ l)) : diagStripCell x n k l = rot180Tile
      (diagTopRight (diagBotU x n) (diagLeftU x n) n ((n : ℤ) - 1 - k) ((n : ℤ) - 1 - l)) := by
  simp only [diagStripCell]; split_ifs <;> first | omega | rfl
private theorem diagStripCell_out {x : Zd 2 → BicolorTile} {n : ℕ} {k l : ℤ}
    (hnot1 : ¬ (0 ≤ k ∧ 0 ≤ l)) (hnot2 : ¬ (k < n ∧ l < n)) :
    diagStripCell x n k l = t0000 := by
  simp only [diagStripCell]; split_ifs <;> first | omega | rfl

private theorem diagStripExtend_spec {S : Set BicolorTile}
    (h1 : (sec3T1 : Set BicolorTile) ⊆ S) (h3 : S ⊆ (sec3T3 : Set BicolorTile))
    {x : Zd 2 → BicolorTile} (hx : x ∈ wangSubshift S) {n : ℕ} (hn : 1 ≤ n) :
    (fun q : Zd 2 ↦ diagStripCell x n (q 0) (q 1)) ∈ wangSubshift S ∧
    (∀ q ∈ cubeS 2 n, diagStripCell x n (q 0) (q 1) = x q) ∧
    ∀ q : Zd 2, 2 * n < (q 0 - q 1).natAbs → diagStripCell x n (q 0) (q 1) = t0000 := by
  have hx3 : x ∈ wangSubshift (sec3T3 : Set BicolorTile) := hx.mono h3
  have hadjBot : NoAdjTrue (diagBotU x n) := fun i ⟨hb1, hb2⟩ ↦ by
    dsimp [diagBotU] at hb1 hb2
    rw [show (n : ℤ) - 1 - i = ((n : ℤ) - 1 - (i + 1)) + 1 by ring] at hb1
    exact sec3T3_noAdjTrue_bottom hx3 0 ((n : ℤ) - 1 - (i + 1)) ⟨hb2, hb1⟩
  have hadjTop : NoAdjTrue (diagTopU x n) := sec3T3_noAdjTrue_top hx3 ((n : ℤ) - 1)
  obtain ⟨ht_mem, ht_hor, ht_ver, ht_top, ht_right, ht_left0, ht_bot0, ht_far⟩ :=
    diagTopRight_spec hadjTop (uRight := diagRightU x n) (n := n)
  obtain ⟨hb_mem, hb_hor, hb_ver, hb_top, hb_right, hb_left0, hb_bot0, hb_far⟩ :=
    diagTopRight_spec hadjBot (uRight := diagLeftU x n) (n := n)
  refine ⟨⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · dsimp [diagStripCell]; split_ifs <;>
      first | exact hx.1 _ | exact h1 (Finset.mem_coe.mpr (ht_mem _ _)) |
        exact h1 (Finset.mem_coe.mpr (rot180Tile_mem_sec3T1 (hb_mem _ _))) |
        exact h1 (Finset.mem_coe.mpr (by decide))
  · dsimp only; rw [show (q + vec2 1 0) 0 = q 0 + 1 by simp, show (q + vec2 1 0) 1 = q 1 by simp]
    generalize q 0 = k; generalize q 1 = l; by_cases hl0 : 0 ≤ l
    · by_cases hln : l < n
      · by_cases hk0 : k + 1 < 0
        · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_bl (by omega) (by omega),
            (rot180Tile_edges _).2.2.1, (rot180Tile_edges _).1,
            show (n : ℤ) - 1 - k = ((n : ℤ) - 1 - (k + 1)) + 1 by ring]
          exact (hb_hor _ _ (by omega) (by omega) (by omega) (by omega)).symm
        · by_cases hk_eq : k + 1 = 0
          · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_in (by omega) ⟨hl0, hln⟩,
              (rot180Tile_edges _).2.2.1, show (n : ℤ) - 1 - k = n by omega,
              hb_right ((n : ℤ) - 1 - l) (by omega) (by omega)]
            simp [diagLeftU, hk_eq, show (n : ℤ) - 1 - ((n : ℤ) - 1 - l) = l by ring]
          · by_cases hk1n : k + 1 < n
            · rw [diagStripCell_in (by omega) ⟨hl0, hln⟩, diagStripCell_in (by omega) ⟨hl0, hln⟩]
              have h := hx.2.1 (vec2 k l); rw [vec2_step_x] at h; exact h
            · by_cases hkn : k < n
              · rw [diagStripCell_in (by omega) ⟨hl0, hln⟩, diagStripCell_tr (by omega) (by omega),
                  show k + 1 = n by omega, ht_right l hl0 hln]
                simp [diagRightU, show k = (n : ℤ) - 1 by omega]
              · rw [diagStripCell_tr (by omega) (by omega), diagStripCell_tr (by omega) (by omega)]
                exact ht_hor k l (by omega) hl0 (by omega) (by omega)
      · by_cases hk0 : k + 1 < 0
        · rw [diagStripCell_out (by omega) (by omega), diagStripCell_out (by omega) (by omega)]
          simp [tile_edges]
        · by_cases hk_eq : k + 1 = 0
          · rw [diagStripCell_out (by omega) (by omega), diagStripCell_tr (by omega) (by omega),
              hk_eq, ht_left0 l hl0]; simp [tile_edges]
          · rw [diagStripCell_tr (by omega) (by omega), diagStripCell_tr (by omega) (by omega)]
            exact ht_hor k l (by omega) hl0 (by omega) (by omega)
    · by_cases hk1n : k + 1 < n
      · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_bl (by omega) (by omega),
          (rot180Tile_edges _).2.2.1, (rot180Tile_edges _).1,
          show (n : ℤ) - 1 - k = ((n : ℤ) - 1 - (k + 1)) + 1 by ring]
        exact (hb_hor _ _ (by omega) (by omega) (by omega) (by omega)).symm
      · by_cases hkn : k < n
        · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_out (by omega) (by omega),
            (rot180Tile_edges _).2.2.1, show (n : ℤ) - 1 - k = 0 by omega, hb_left0 _ (by omega)]
          simp [tile_edges]
        · rw [diagStripCell_out (by omega) (by omega), diagStripCell_out (by omega) (by omega)]
          simp [tile_edges]
  · dsimp only; rw [show (q + vec2 0 1) 0 = q 0 by simp, show (q + vec2 0 1) 1 = q 1 + 1 by simp]
    generalize q 0 = k; generalize q 1 = l; by_cases hk0 : 0 ≤ k
    · by_cases hkn : k < n
      · by_cases hl0 : l + 1 < 0
        · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_bl (by omega) (by omega),
            (rot180Tile_edges _).2.1, (rot180Tile_edges _).2.2.2,
            show (n : ℤ) - 1 - l = ((n : ℤ) - 1 - (l + 1)) + 1 by ring]
          exact (hb_ver _ _ (by omega) (by omega) (by omega) (by omega)).symm
        · by_cases hl_eq : l + 1 = 0
          · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_in ⟨hk0, hkn⟩ (by omega),
              (rot180Tile_edges _).2.1, show (n : ℤ) - 1 - l = n by omega,
              hb_top ((n : ℤ) - 1 - k) (by omega) (by omega)]
            simp [diagBotU, hl_eq, show (n : ℤ) - 1 - ((n : ℤ) - 1 - k) = k by ring]
          · by_cases hl1n : l + 1 < n
            · rw [diagStripCell_in ⟨hk0, hkn⟩ (by omega), diagStripCell_in ⟨hk0, hkn⟩ (by omega)]
              have h := hx.2.2 (vec2 k l); rw [vec2_step_y] at h; exact h
            · by_cases hln : l < n
              · rw [diagStripCell_in ⟨hk0, hkn⟩ (by omega), diagStripCell_tr (by omega) (by omega),
                  show l + 1 = n by omega, ht_top k hk0 hkn]
                simp [diagTopU, show l = (n : ℤ) - 1 by omega]
              · rw [diagStripCell_tr (by omega) (by omega), diagStripCell_tr (by omega) (by omega)]
                exact ht_ver k l hk0 (by omega) (by omega) (by omega)
      · by_cases hl0 : l + 1 < 0
        · rw [diagStripCell_out (by omega) (by omega), diagStripCell_out (by omega) (by omega)]
          simp [tile_edges]
        · by_cases hl_eq : l + 1 = 0
          · rw [diagStripCell_out (by omega) (by omega), diagStripCell_tr (by omega) (by omega),
              hl_eq, ht_bot0 k hk0]; simp [tile_edges]
          · rw [diagStripCell_tr (by omega) (by omega), diagStripCell_tr (by omega) (by omega)]
            exact ht_ver k l hk0 (by omega) (by omega) (by omega)
    · by_cases hl1n : l + 1 < n
      · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_bl (by omega) (by omega),
          (rot180Tile_edges _).2.1, (rot180Tile_edges _).2.2.2,
          show (n : ℤ) - 1 - l = ((n : ℤ) - 1 - (l + 1)) + 1 by ring]
        exact (hb_ver _ _ (by omega) (by omega) (by omega) (by omega)).symm
      · by_cases hln : l < n
        · rw [diagStripCell_bl (by omega) (by omega), diagStripCell_out (by omega) (by omega),
            (rot180Tile_edges _).2.1, show (n : ℤ) - 1 - l = 0 by omega, hb_bot0 _ (by omega)]
          simp [tile_edges]
        · rw [diagStripCell_out (by omega) (by omega), diagStripCell_out (by omega) (by omega)]
          simp [tile_edges]
  · have hqS := mem_cubeS_iff.mp hq; rw [diagStripCell_in (hqS 0) (hqS 1)]
    congr 1; funext idx; fin_cases idx <;> simp
  · dsimp [diagStripCell]; split_ifs <;>
      first | omega | exact ht_far _ _ (by exact_mod_cast hq) |
        rw [hb_far ((n : ℤ) - 1 - q 0) ((n : ℤ) - 1 - q 1) (by omega), rot180Tile_t0000] | rfl

private theorem areIndependent_horizStrip {T : Set BicolorTile}
    (h1 : (sec3T1 : Set BicolorTile) ⊆ T)
    (h2_or_3 : (sec3T2 : Set BicolorTile) ⊆ T ∨ T ⊆ (sec3T3 : Set BicolorTile))
    {n : ℕ} (hn : 1 ≤ n) {p : Zd 2} (hp1 : 3 * n ≤ (p 1).natAbs) :
    AreIndependent (wangSubshift T) (cubeS 2 n) (shiftSet p (cubeS 2 n)) :=
  areIndependent_cubeS_of_disjoint_support
    (R := {q : Zd 2 | -(n : ℤ) ≤ q 1 ∧ q 1 < 2 * (n : ℤ)})
    (fun q hq ↦ by have h := mem_cubeS_iff.mp (Finset.mem_coe.mp hq) 1; dsimp; omega)
    (Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
      have h2 := mem_shiftSet_iff.mp hq2; dsimp at hq1 h2; omega)
    fun x hx ↦ let ⟨hy, hyS, hyOut⟩ := horizStripExtend_spec h1 h2_or_3 hx hn
      ⟨_, hy, hyS, fun q hq ↦ hyOut q (by dsimp at hq; omega)⟩

private theorem isMixing_wangSubshift_of_sec3T1_subset_sec3T3 {S : Set BicolorTile}
    (h1 : (sec3T1 : Set BicolorTile) ⊆ S) (h3 : S ⊆ (sec3T3 : Set BicolorTile)) :
    IsMixing (wangSubshift S) := by
  refine isMixing_of_cubeS_independent fun n hn ↦ ⟨7 * n, fun p hp ↦ ?_⟩
  rw [zdDist_zero_le_iff] at hp; by_cases hp1 : 3 * n ≤ (p 1).natAbs
  · exact areIndependent_horizStrip h1 (Or.inr h3) hn hp1
  · refine areIndependent_cubeS_of_disjoint_support
      (R := {q : Zd 2 | (q 0 - q 1).natAbs ≤ 2 * n})
      (fun q hq ↦ by
        have h := mem_cubeS_iff.mp (Finset.mem_coe.mp hq); have := h 0; have := h 1; dsimp; omega)
      (Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
        have h2 := mem_shiftSet_iff.mp hq2; dsimp at hq1 h2; omega)
      fun x hx ↦ let ⟨hy, hyS, hyOut⟩ := diagStripExtend_spec h1 h3 hx hn
        ⟨_, hy, hyS, fun q hq ↦ hyOut q (by dsimp at hq; omega)⟩

/-- Lemma 3.2 (`lem_stairs_mixing`): the Wang subshift induced by `sec3T1` is mixing. -/
theorem isMixing_sec3T1 : IsMixing (wangSubshift (sec3T1 : Set BicolorTile)) :=
  isMixing_wangSubshift_of_sec3T1_subset_sec3T3 Subset.rfl
    (Finset.coe_subset.mpr sec3T1_subset_sec3T3)
/-- Lemma 3.2 (`lem_stairs_mixing`): the Wang subshift induced by `sec3T3` is mixing. -/
theorem isMixing_sec3T3 : IsMixing (wangSubshift (sec3T3 : Set BicolorTile)) :=
  isMixing_wangSubshift_of_sec3T1_subset_sec3T3
    (Finset.coe_subset.mpr sec3T1_subset_sec3T3) Subset.rfl

/-- Lemma 3.3 (`lem_stairs_mixing1`): every bicolor Wang tileset `T` containing `sec3T2` induces a
mixing `ℤ^2`-subshift. -/
theorem isMixing_wangSubshift_of_sec3T2_subset {T : Set BicolorTile}
    (h2 : (sec3T2 : Set BicolorTile) ⊆ T) : IsMixing (wangSubshift T) := by
  have h1 : (sec3T1 : Set BicolorTile) ⊆ T := (Finset.coe_subset.mpr sec3T1_subset_sec3T2).trans h2
  refine isMixing_of_cubeS_independent fun n hn ↦ ⟨3 * n, fun p hp ↦ ?_⟩
  rw [zdDist_zero_le_iff] at hp; rcases hp with hp0 | hp1
  · refine areIndependent_cubeS_of_disjoint_support
      (R := {q : Zd 2 | -(n : ℤ) ≤ q 0 ∧ q 0 < 2 * (n : ℤ)})
      (fun q hq ↦ by have h := mem_cubeS_iff.mp (Finset.mem_coe.mp hq) 0; dsimp; omega)
      (Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
        have h2' := mem_shiftSet_iff.mp hq2; dsimp at hq1 h2'; omega)
      fun x hx ↦ ?_
    have h2Diag : (sec3T2 : Set BicolorTile) ⊆ reflDiagTile '' T := fun t ht ↦
      ⟨reflDiagTile t, h2 (Finset.mem_coe.mpr (reflDiagTile_mem_sec3T2 ht)), reflDiagTile_invol t⟩
    obtain ⟨hyD, hyDS, hyDOut⟩ := horizStripExtend_spec
      ((Finset.coe_subset.mpr sec3T1_subset_sec3T2).trans h2Diag)
      (Or.inl h2Diag) (reflDiag_wangSubshift hx) hn
    have hmono : reflDiagTile '' (reflDiagTile '' T) ⊆ T := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rwa [reflDiagTile_invol]
    refine ⟨_, (reflDiag_wangSubshift hyD).mono hmono, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have hqD : vec2 (q 1) (q 0) ∈ cubeS 2 n := mem_cubeS_iff.mpr fun idx ↦ by
        have h := mem_cubeS_iff.mp hq; fin_cases idx <;> simp [h 0, h 1]
      rw [hyDS (vec2 (q 1) (q 0)) hqD, vec2_one_idx, vec2_zero_idx, eta_vec2 q, reflDiagTile_invol]
    · rw [hyDOut (vec2 (q 1) (q 0)) (by dsimp at hq ⊢; omega), reflDiagTile_t0000]
  · exact areIndependent_horizStrip h1 (Or.inl h2) hn hp1

/-- The Wang subshift induced by `sec3T2` is mixing. -/
theorem isMixing_sec3T2 : IsMixing (wangSubshift (sec3T2 : Set BicolorTile)) :=
  isMixing_wangSubshift_of_sec3T2_subset Subset.rfl
/-- The Wang subshift induced by `sec3T5` is mixing. -/
theorem isMixing_sec3T5 : IsMixing (wangSubshift (sec3T5 : Set BicolorTile)) :=
  isMixing_wangSubshift_of_sec3T2_subset (Finset.coe_subset.mpr sec3T2_subset_sec3T5)
/-- The Wang subshift induced by `sec3T6` is mixing. -/
theorem isMixing_sec3T6 : IsMixing (wangSubshift (sec3T6 : Set BicolorTile)) :=
  isMixing_wangSubshift_of_sec3T2_subset (Finset.coe_subset.mpr sec3T2_subset_sec3T6)
/-- The Wang subshift induced by `sec3T8` is mixing. -/
theorem isMixing_sec3T8 : IsMixing (wangSubshift (sec3T8 : Set BicolorTile)) :=
  isMixing_wangSubshift_of_sec3T2_subset (Finset.coe_subset.mpr sec3T2_subset_sec3T8)

/-- Every tileset in `sec3Tilesets` induces a mixing Wang subshift. -/
theorem isMixing_of_mem_sec3Tilesets {T : Finset BicolorTile} (hT : T ∈ sec3Tilesets) :
    IsMixing (wangSubshift (T : Set BicolorTile)) := by
  have h : T ∈ [sec3T1, sec3T2, sec3T3, sec3T4, sec3T5, sec3T6, sec3T7, sec3T8] := hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [isMixing_sec3T1, isMixing_sec3T2, isMixing_sec3T3, isMixing_sec3T4,
    isMixing_sec3T5, isMixing_sec3T6, isMixing_sec3T7, isMixing_sec3T8]

/-! ### Theorem 3.2 (`thm_wires_notC0`): non-membership in `L^0` for `sec3T1`..`sec3T8` -/

private theorem not_inL0_of_ram_mix {T : Finset BicolorTile}
    (hr : IsRamified (wangSubshift (T : Set BicolorTile)))
    (hm : IsMixing (wangSubshift (T : Set BicolorTile))) :
    ¬ InL0 2 (wangSubshift (T : Set BicolorTile)) :=
  not_inL0_of_isRamified_of_isWeaklyMixing hr (hm.isWeaklyMixing (by decide))

/-- The Wang subshift induced by `sec3T1` does not belong to `L^0`. -/
theorem not_inL0_sec3T1 : ¬ InL0 2 (wangSubshift (sec3T1 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T1 isMixing_sec3T1
/-- The Wang subshift induced by `sec3T2` does not belong to `L^0`. -/
theorem not_inL0_sec3T2 : ¬ InL0 2 (wangSubshift (sec3T2 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T2 isMixing_sec3T2
/-- The Wang subshift induced by `sec3T3` does not belong to `L^0`. -/
theorem not_inL0_sec3T3 : ¬ InL0 2 (wangSubshift (sec3T3 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T3 isMixing_sec3T3
/-- The Wang subshift induced by `sec3T4` does not belong to `L^0`. -/
theorem not_inL0_sec3T4 : ¬ InL0 2 (wangSubshift (sec3T4 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T4 isMixing_sec3T4
/-- The Wang subshift induced by `sec3T5` does not belong to `L^0`. -/
theorem not_inL0_sec3T5 : ¬ InL0 2 (wangSubshift (sec3T5 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T5 isMixing_sec3T5
/-- The Wang subshift induced by `sec3T6` does not belong to `L^0`. -/
theorem not_inL0_sec3T6 : ¬ InL0 2 (wangSubshift (sec3T6 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T6 isMixing_sec3T6
/-- The Wang subshift induced by `sec3T7` does not belong to `L^0`. -/
theorem not_inL0_sec3T7 : ¬ InL0 2 (wangSubshift (sec3T7 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T7 isMixing_sec3T7
/-- The Wang subshift induced by `sec3T8` does not belong to `L^0`. -/
theorem not_inL0_sec3T8 : ¬ InL0 2 (wangSubshift (sec3T8 : Set BicolorTile)) :=
  not_inL0_of_ram_mix isRamified_sec3T8 isMixing_sec3T8

/-- Theorem 3.2 (`thm_wires_notC0`): for every representative tileset `T ∈ sec3Tilesets`
(`sec3T1`..`sec3T8`), the induced Wang subshift `wangSubshift T` is ramified, mixing, and
therefore does not belong to `L^0`. -/
theorem thm_wires_notC0 {T : Finset BicolorTile} (hT : T ∈ sec3Tilesets) :
    IsRamified (wangSubshift (T : Set BicolorTile)) ∧
    IsMixing (wangSubshift (T : Set BicolorTile)) ∧
    ¬ InL0 2 (wangSubshift (T : Set BicolorTile)) :=
  ⟨isRamified_of_mem_sec3Tilesets hT, isMixing_of_mem_sec3Tilesets hT,
    not_inL0_of_ram_mix (isRamified_of_mem_sec3Tilesets hT) (isMixing_of_mem_sec3Tilesets hT)⟩

end Papers.arxiv_2411_08939
