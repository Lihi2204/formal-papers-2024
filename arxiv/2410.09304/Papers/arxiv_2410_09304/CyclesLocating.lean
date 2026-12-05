module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, A. N. M Salman,
   Pritta Etriana Putri, "The Locating Rainbow Connection Number of the Edge Corona of a Graph
   with a Complete Graph", arXiv:2410.09304, https://arxiv.org/abs/2410.09304v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09304.CyclesRegimes

/-!
# Locating Rainbow Connection Number of Edge Corona of Cycles with Complete Graphs

Formalization of Theorem 12 (Section 2.3) and the Regime 3 upper-bound constructions from
Ariestha Widyastuty Bustan, A. N. M. Salman, and Pritta Etriana Putri, *The Locating Rainbow
Connection Number of the Edge Corona of a Graph with a Complete Graph* (`arXiv:2410.09304v1`),
under standard Lean axioms.

## Main declarations

* `rvcl_edgeCorona_cycleGraph_completeGraph`: exact locating rainbow connection number
  $\mathrm{rvcl}(C_m \diamond K_n)$ across all three parameter regimes ($m \ge 3$, $n \ge 2$):
  $n + 1$ for $m = 3$ or $m \ge 4$ with $n \ge m - 1$;
  $\max\{\lceil m/2 \rceil + 1, n + 2\}$ for $m \ge 4$ with $\lceil m/2 \rceil - 1 \le n < m - 1$;
  and $\lceil m/2 \rceil$ for $m \ge 5$ with $n \le \lceil m/2 \rceil - 2$.
* `rvcl_edgeCorona_cycleGraphFin`: specialization of `rvcl_edgeCorona_cycleGraph_completeGraph`
  to `completeGraph (Fin n)`.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 2.3, Theorem 12 (lines 298--312, Regime 3 proof lines 459--537):
  `rvcl_edgeCorona_cycleGraph_completeGraph`, `rvcl_edgeCorona_cycleGraphFin`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

/-! ### 1. Regime 3: `5 ≤ m` and `2 ≤ n ≤ (m + 1) / 2 - 2` (`rvcl = (m + 1) / 2`) -/

section Regime3

private def cycBlock {R : ℕ} (hR : 0 < R) (a L : ℕ) : Finset (Fin R) :=
  (Finset.range L).image (fun t ↦ ⟨(a + t) % R, Nat.mod_lt _ hR⟩)

private lemma card_cycBlock {R : ℕ} (hR : 0 < R) (a : ℕ) {L : ℕ} (hL : L ≤ R) :
    (cycBlock hR a L).card = L := by
  dsimp only [cycBlock]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  exact add_mod_cancel_left a (by omega) (by omega) (congrArg Fin.val heq)

private def exitSet {R : ℕ} (hR : 0 < R) (T : Finset (Fin R)) : Finset (Fin R) :=
  T.filter (fun x ↦ (⟨(x.1 + 1) % R, Nat.mod_lt _ hR⟩ : Fin R) ∉ T)

private lemma exitSet_cycBlock {R : ℕ} (hR : 0 < R) (a : ℕ) {L : ℕ}
    (hL1 : 1 ≤ L) (hL_lt : L < R) :
    exitSet hR (cycBlock hR a L) = {⟨(a + (L - 1)) % R, Nat.mod_lt _ hR⟩} := by
  ext x
  simp only [exitSet, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx_in, hx_out⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx_in
    rw [Finset.mem_range] at ht
    by_cases ht_last : t = L - 1
    · subst ht_last; rfl
    · exfalso; refine hx_out (Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), ?_⟩)
      ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
  · rintro rfl
    refine ⟨Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩, fun hmem ↦ ?_⟩
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at ht
    have hv : (a + L) % R = (a + t) % R := by
      have hv0 := (congrArg Fin.val heq).symm
      dsimp only at hv0
      rwa [Nat.mod_add_mod, show a + (L - 1) + 1 = a + L by omega] at hv0
    have hc := add_mod_cancel_left a hL_lt (by omega : t < R) hv
    omega

private lemma cycBlock_inj_mod {R : ℕ} (hR : 0 < R) {L : ℕ} (hL1 : 1 ≤ L) (hL_lt : L < R)
    {a b : ℕ} (h : cycBlock hR a L = cycBlock hR b L) :
    a % R = b % R := by
  have hex := congrArg (exitSet hR) h
  rw [exitSet_cycBlock hR a hL1 hL_lt, exitSet_cycBlock hR b hL1 hL_lt,
    Finset.singleton_inj] at hex
  have hv : ((L - 1) + a % R) % R = ((L - 1) + b % R) % R := by
    have hv0 := congrArg Fin.val hex
    dsimp only at hv0
    simpa [Nat.add_comm, Nat.add_mod_mod] using hv0
  exact add_mod_cancel_left (L - 1) (Nat.mod_lt a hR) (Nat.mod_lt b hR) hv

private def flareColR3Two {m : ℕ} (hm9 : 9 ≤ m) (i : Fin m) (k : Fin 2) :
    Fin ((m + 1) / 2) :=
  if i.1 < (m + 1) / 2 then ⟨(i.1 + k.1) % ((m + 1) / 2), Nat.mod_lt _ (by omega)⟩
  else if i.1 < m - 1 then ⟨(i.1 + 2 + k.1) % ((m + 1) / 2), Nat.mod_lt _ (by omega)⟩
  else if m % 2 = 0 then ⟨1 + k.1, by have := k.2; omega⟩
  else if k.1 = 0 then ⟨1, by omega⟩
  else ⟨(m + 1) / 2 - 1, by omega⟩

private lemma rvcl_edgeCorona_cycleGraph_le_regime3_two {m : ℕ} (hm9 : 9 ≤ m) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin 2))) ≤ (m + 1) / 2 := by
  classical
  have hm3 : 3 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  let R := (m + 1) / 2
  have hR5 : 5 ≤ R := by dsimp only [R]; omega
  have hR0 : 0 < R := by omega
  let G := edgeCorona (cycleGraph m) (completeGraph (Fin 2))
  let c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin 2) → Fin R := fun x ↦ match x with
    | .inl u => ⟨u.1 % R, Nat.mod_lt _ hR0⟩
    | .inr (e, k) => flareColR3Two hm9 ((cycleEdgeEquiv hm3).symm e) k
  have hrvp : IsRainbowVertexColoring G c :=
    isRainbowVertexColoring_edgeCorona_cycleGraph_of_mod hm4 le_rfl _ fun _ ↦ rfl
  let S : Fin m → Finset (Fin R) := fun i ↦
    Finset.univ.image (flareColR3Two hm9 i)
  have hS_img : ∀ i : Fin m,
      Finset.univ.image (fun k : Fin 2 ↦ c (.inr (cycleEdge hm3 i, k))) = S i := fun i ↦ by
    have hsymm : (cycleEdgeEquiv hm3).symm (cycleEdge hm3 i) = i :=
      (cycleEdgeEquiv hm3).symm_apply_apply i
    ext α; simp [S, c, hsymm]
  have h01_val : ∀ i : Fin m,
      (flareColR3Two hm9 i 0).1 =
        (if i.1 < R then i.1 % R else if i.1 < m - 1 then (i.1 + 2) % R else 1) ∧
      (flareColR3Two hm9 i 1).1 =
        (if i.1 < R then (i.1 + 1) % R else if i.1 < m - 1 then (i.1 + 3) % R
         else if m % 2 = 0 then 2 else R - 1) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [flareColR3Two, Fin.val_zero, R]
      split_ifs <;> first | rfl | contradiction
    · dsimp only [flareColR3Two, Fin.val_one, R]
      split_ifs <;> first | rfl | contradiction
  have hinj_flare : ∀ i : Fin m, Function.Injective (flareColR3Two hm9 i) := fun i k₁ k₂ h ↦ by
    have hne01 : flareColR3Two hm9 i 0 ≠ flareColR3Two hm9 i 1 := fun heq ↦ by
      have hv := congrArg Fin.val heq
      rw [(h01_val i).1, (h01_val i).2] at hv
      by_cases h1 : i.1 < R
      · simp only [h1, ↓reduceIte] at hv
        have hc := add_mod_cancel_left i.1 (by omega : 0 < R) (by omega : 1 < R) (by simpa using hv)
        omega
      · simp only [h1, ↓reduceIte] at hv
        by_cases h2 : i.1 < m - 1
        · simp only [h2, ↓reduceIte] at hv
          have hc := add_mod_cancel_left (i.1 + 2) (by omega : 0 < R) (by omega : 1 < R)
            (by simpa [Nat.add_assoc] using hv)
          omega
        · simp only [h2, ↓reduceIte] at hv
          split_ifs at hv <;> omega
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · exact (hne01 h).elim
    · exact (hne01 h.symm).elim
    · rfl
  have hS_mem : ∀ (i : Fin m) (α : Fin R), α ∈ S i ↔
      if i.1 < R then α.1 = i.1 % R ∨ α.1 = (i.1 + 1) % R
      else if i.1 < m - 1 then α.1 = (i.1 + 2) % R ∨ α.1 = (i.1 + 3) % R
      else if m % 2 = 0 then α.1 = 1 ∨ α.1 = 2
      else α.1 = 1 ∨ α.1 = R - 1 := fun i α ↦ by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    dsimp only [S]
    rw [huniv, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, (h01_val i).1, (h01_val i).2]
    split_ifs <;> tauto
  have hsh_mod : ∀ u : Fin m,
      (shiftFin u 1).1 % R = if u.1 + 1 < m then (u.1 + 1) % R else 0 := fun u ↦ by
    rw [val_shiftFin]
    split_ifs with hlt
    · rw [Nat.mod_eq_of_lt hlt]
    · have hum : u.1 + 1 = m := by have := u.2; omega
      rw [hum, Nat.mod_self, Nat.zero_mod]
  have hball_inr : ∀ (i : Fin m) (k : Fin 2),
      ballOneColors G c (.inr (cycleEdge hm3 i, k)) =
        if i.1 < R then cycBlock hR0 i.1 2
        else if i.1 < m - 1 then cycBlock hR0 i.1 4
        else if m % 2 = 0 then cycBlock hR0 (R - 1) 4
        else cycBlock hR0 (R - 2) 4 := fun i k ↦ by
    rw [ballOneColors_edgeCorona_cycleGraph_inr hm3 hS_img i k]
    have hi := i.2
    have hcb : ∀ (a L : ℕ) (α : Fin R), α ∈ cycBlock hR0 a L ↔
        ∃ t < L, α.1 = (a + t) % R := fun a L α ↦ by
      simp only [cycBlock, Finset.mem_image, Finset.mem_range, Fin.ext_iff]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
    ext α
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hS_mem i α,
      Fin.ext_iff, Fin.ext_iff]
    change _ ∨ (α.1 = i.1 % R ∨ α.1 = (shiftFin i 1).1 % R) ↔ _
    rw [hsh_mod i]
    by_cases h1 : i.1 < R
    · simp only [h1, show i.1 + 1 < m by dsimp only [R] at h1; omega, ↓reduceIte, hcb]
      constructor
      · rintro ((h | h) | h | h)
        · exact ⟨0, by omega, by simpa using h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨0, by omega, by simpa using h⟩
        · exact ⟨1, by omega, h⟩
      · rintro ⟨t, ht, h⟩
        have ht01 : t = 0 ∨ t = 1 := by omega
        rcases ht01 with rfl | rfl
        · exact Or.inl (Or.inl (by simpa using h))
        · exact Or.inl (Or.inr h)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 < m - 1
      · simp only [h2, show i.1 + 1 < m by omega, ↓reduceIte, hcb]
        constructor
        · rintro ((h | h) | h | h)
          · exact ⟨2, by omega, h⟩
          · exact ⟨3, by omega, h⟩
          · exact ⟨0, by omega, by simpa using h⟩
          · exact ⟨1, by omega, h⟩
        · rintro ⟨t, ht, h⟩
          have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
          rcases ht4 with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (by simpa using h))
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
      · have hi_end : i.1 = m - 1 := by omega
        simp only [h2, show ¬ i.1 + 1 < m by omega, ↓reduceIte]
        by_cases hm_ev : m % 2 = 0
        · have hil : i.1 % R = R - 1 := by
            rw [hi_end, show m - 1 = (R - 1) + R by dsimp only [R]; omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          simp only [hm_ev, ↓reduceIte, hil, hcb]
          have h0 : (R - 1 + 0) % R = R - 1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          have h1' : (R - 1 + 1) % R = 0 := by rw [show R - 1 + 1 = R by omega, Nat.mod_self]
          have h2' : (R - 1 + 2) % R = 1 := by
            rw [show R - 1 + 2 = 1 + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h3' : (R - 1 + 3) % R = 2 := by
            rw [show R - 1 + 3 = 2 + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          constructor
          · rintro ((h | h) | h | h)
            · exact ⟨2, by omega, h.trans h2'.symm⟩
            · exact ⟨3, by omega, h.trans h3'.symm⟩
            · exact ⟨0, by omega, h.trans h0.symm⟩
            · exact ⟨1, by omega, h.trans h1'.symm⟩
          · rintro ⟨t, ht, h⟩
            have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
            rcases ht4 with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl (h.trans h0))
            · exact Or.inr (Or.inr (h.trans h1'))
            · exact Or.inl (Or.inl (h.trans h2'))
            · exact Or.inl (Or.inr (h.trans h3'))
        · have hil : i.1 % R = R - 2 := by
            rw [hi_end, show m - 1 = (R - 2) + R by dsimp only [R]; omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          simp only [hm_ev, ↓reduceIte, hil, hcb]
          have h0 : (R - 2 + 0) % R = R - 2 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          have h1' : (R - 2 + 1) % R = R - 1 := by
            rw [show R - 2 + 1 = R - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have h2' : (R - 2 + 2) % R = 0 := by rw [show R - 2 + 2 = R by omega, Nat.mod_self]
          have h3' : (R - 2 + 3) % R = 1 := by
            rw [show R - 2 + 3 = 1 + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          constructor
          · rintro ((h | h) | h | h)
            · exact ⟨3, by omega, h.trans h3'.symm⟩
            · exact ⟨1, by omega, h.trans h1'.symm⟩
            · exact ⟨0, by omega, h.trans h0.symm⟩
            · exact ⟨2, by omega, h.trans h2'.symm⟩
          · rintro ⟨t, ht, h⟩
            have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
            rcases ht4 with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl (h.trans h0))
            · exact Or.inl (Or.inr (h.trans h1'))
            · exact Or.inr (Or.inr (h.trans h2'))
            · exact Or.inl (Or.inl (h.trans h3'))
  have hball_inl_gen : ∀ u : Fin m,
      ballOneColors G c (.inl u) =
        ballOneColors G c (.inr (cycleEdge hm3 (prevFin hm3 u), 0)) ∪
          ballOneColors G c (.inr (cycleEdge hm3 u, 0)) := fun u ↦ by
    ext α
    rw [mem_ballOneColors_iff, Finset.mem_union,
      ballOneColors_edgeCorona_cycleGraph_inr hm3 hS_img (prevFin hm3 u) 0,
      ballOneColors_edgeCorona_cycleGraph_inr hm3 hS_img u 0,
      Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton, shiftFin_prevFin hm3 u]
    constructor
    · rintro (rfl | ⟨y, rfl, hadj⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · cases y with
        | inl v =>
          rcases eq_shiftFin_one_or_eq_shiftFin_one hm3 (edgeCorona_adj_inl_inl.mp hadj) with
            rfl | hu_eq
          · exact Or.inr (Or.inr (Or.inr rfl))
          · have hv : v = prevFin hm3 u := by rw [hu_eq]; exact (prevFin_shiftFin hm3 v).symm
            subst hv; exact Or.inl (Or.inr (Or.inl rfl))
        | inr ew =>
          rcases ew with ⟨e, k⟩
          obtain ⟨i, rfl⟩ := cycleEdge_surjective hm3 e
          rcases (mem_cycleEdge_iff_prev hm3 u i).mp (edgeCorona_adj_inl_inr.mp hadj) with
            hi_eq | hi_eq
          · rw [hi_eq]
            exact Or.inr (Or.inl (hS_img u ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
          · rw [hi_eq]
            exact Or.inl (Or.inl (hS_img _ ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
    · rintro ((hα | rfl | rfl) | (hα | rfl | rfl))
      · rw [← hS_img (prevFin hm3 u), Finset.mem_image] at hα
        obtain ⟨k, _, rfl⟩ := hα
        exact Or.inr ⟨.inr (cycleEdge hm3 (prevFin hm3 u), k), rfl,
          edgeCorona_adj_inl_inr.mpr ((mem_cycleEdge_iff_prev hm3 u _).mpr (Or.inr rfl))⟩
      · have hadj_pu : (cycleGraph m).Adj u (prevFin hm3 u) := by
          have h := (cycleGraph_adj_shiftFin_one hm3 (prevFin hm3 u)).symm
          rwa [shiftFin_prevFin hm3 u] at h
        exact Or.inr ⟨.inl (prevFin hm3 u), rfl, edgeCorona_adj_inl_inl.mpr hadj_pu⟩
      · exact Or.inl rfl
      · rw [← hS_img u, Finset.mem_image] at hα
        obtain ⟨k, _, rfl⟩ := hα
        exact Or.inr ⟨.inr (cycleEdge hm3 u, k), rfl,
          edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left _ _)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨.inl (shiftFin u 1), rfl,
          edgeCorona_adj_inl_inl.mpr (cycleGraph_adj_shiftFin_one hm3 u)⟩
  have hcb_union : ∀ (a L₁ L₂ : ℕ), 1 ≤ L₁ → cycBlock hR0 a L₁ ∪ cycBlock hR0 (a + 1) L₂ =
      cycBlock hR0 a (max L₁ (L₂ + 1)) := fun a L₁ L₂ hL₁ ↦ by
    ext α
    simp only [cycBlock, Finset.mem_union, Finset.mem_image, Finset.mem_range, Fin.ext_iff]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, by omega, h⟩
      · exact ⟨t + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 t] using h⟩
    · rintro ⟨t, ht, h⟩
      by_cases ht0 : t = 0
      · subst ht0; exact Or.inl ⟨0, by omega, h⟩
      · by_cases ht2 : t - 1 < L₂
        · exact Or.inr ⟨t - 1, ht2, by
            have : a + 1 + (t - 1) = a + t := by omega
            rwa [this]⟩
        · exact Or.inl ⟨t, by omega, h⟩
  have hcb_mod : ∀ a L : ℕ, cycBlock hR0 (a % R) L = cycBlock hR0 a L := fun a L ↦ by
    ext α; simp [cycBlock, Nat.mod_add_mod]
  have hball_inl : ∀ u : Fin m,
      ballOneColors G c (.inl u) =
        if u.1 = 0 then
          if m % 2 = 0 then cycBlock hR0 (R - 1) 4 else cycBlock hR0 (R - 2) 4
        else if u.1 < R then cycBlock hR0 (u.1 - 1) 3
        else if u.1 < m - 1 then cycBlock hR0 (u.1 - 1) 5
        else if m % 2 = 0 then cycBlock hR0 (R - 2) 5
        else cycBlock hR0 (R - 3) 5 := fun u ↦ by
    rw [hball_inl_gen u, hball_inr (prevFin hm3 u) 0, hball_inr u 0]
    have hu := u.2
    by_cases hu0 : u.1 = 0
    · have hpv : (prevFin hm3 u).1 = m - 1 := by
        rw [val_prevFin, hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      simp only [hu0, hpv, show ¬ m - 1 < R by dsimp only [R]; omega,
        show ¬ m - 1 < m - 1 by omega, show (0 : ℕ) < R from hR0, ↓reduceIte]
      split_ifs with hm_ev
      · refine Finset.union_eq_left.mpr (fun α hα ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hα
        rw [Finset.mem_range] at ht
        refine Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), ?_⟩
        ext; dsimp only
        rw [show R - 1 + (t + 1) = t + R by omega, Nat.add_mod_right, Nat.zero_add]
      · refine Finset.union_eq_left.mpr (fun α hα ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hα
        rw [Finset.mem_range] at ht
        refine Finset.mem_image.mpr ⟨t + 2, Finset.mem_range.mpr (by omega), ?_⟩
        ext; dsimp only
        rw [show R - 2 + (t + 2) = t + R by omega, Nat.add_mod_right, Nat.zero_add]
    · have hpv : (prevFin hm3 u).1 = u.1 - 1 := by
        rw [val_prevFin, show u.1 + m - 1 = (u.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp only [hu0, hpv, ↓reduceIte]
      by_cases huR : u.1 < R
      · simp only [huR, show u.1 - 1 < R by omega, ↓reduceIte]
        have := hcb_union (u.1 - 1) 2 2 (by omega)
        rwa [show u.1 - 1 + 1 = u.1 by omega] at this
      · simp only [huR, ↓reduceIte]
        by_cases hu_mid : u.1 < m - 1
        · simp only [hu_mid, ↓reduceIte]
          by_cases hu_eqR : u.1 = R
          · simp only [show u.1 - 1 < R by omega, ↓reduceIte]
            have := hcb_union (u.1 - 1) 2 4 (by omega)
            rwa [show u.1 - 1 + 1 = u.1 by omega] at this
          · simp only [show ¬ u.1 - 1 < R by omega, show u.1 - 1 < m - 1 by omega, ↓reduceIte]
            have := hcb_union (u.1 - 1) 4 4 (by omega)
            rwa [show u.1 - 1 + 1 = u.1 by omega] at this
        · have hu_end : u.1 = m - 1 := by omega
          simp only [hu_mid, show ¬ u.1 - 1 < R by dsimp only [R]; omega,
            show u.1 - 1 < m - 1 by omega, ↓reduceIte]
          split_ifs with hm_ev
          · have hm1_mod : (u.1 - 1) % R = R - 2 := by
              rw [hu_end, show m - 1 - 1 = (R - 2) + R by dsimp only [R]; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [← hcb_mod (u.1 - 1) 4, hm1_mod]
            have := hcb_union (R - 2) 4 4 (by omega)
            rwa [show R - 2 + 1 = R - 1 by omega] at this
          · have hm1_mod : (u.1 - 1) % R = R - 3 := by
              rw [hu_end, show m - 1 - 1 = (R - 3) + R by dsimp only [R]; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [← hcb_mod (u.1 - 1) 4, hm1_mod]
            have := hcb_union (R - 3) 4 4 (by omega)
            rwa [show R - 3 + 1 = R - 2 by omega] at this
  have hcard_inl : ∀ u : Fin m, (ballOneColors G c (.inl u)).card =
      if u.1 = 0 then 4 else if u.1 < R then 3 else 5 := fun u ↦ by
    rw [hball_inl u]
    split_ifs <;> exact card_cycBlock hR0 _ (by omega)
  have hcard_inr : ∀ (i : Fin m) (k : Fin 2),
      (ballOneColors G c (.inr (cycleEdge hm3 i, k))).card =
        if i.1 < R then 2 else 4 := fun i k ↦ by
    rw [hball_inr i k]
    split_ifs <;> exact card_cycBlock hR0 _ (by omega)
  have hinl0_ne_inr : ∀ (i : Fin m) (k : Fin 2),
      c (.inl ⟨0, by omega⟩) = c (.inr (cycleEdge hm3 i, k)) →
      ballOneColors G c (.inl ⟨0, by omega⟩) ≠
        ballOneColors G c (.inr (cycleEdge hm3 i, k)) := fun i k hcol hball ↦ by
    have hi := i.2
    have hci : (c (.inr (cycleEdge hm3 i, k))).1 = 0 := by
      have hv := congrArg Fin.val hcol.symm
      simpa [c] using hv
    have hc_mem : (⟨0, hR0⟩ : Fin R) ∈ S i := by
      rw [← hS_img i]
      refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Fin.ext hci⟩
    have hc_card := congrArg Finset.card hball
    rw [hcard_inl ⟨0, by omega⟩, hcard_inr i k] at hc_card
    simp only [↓reduceIte] at hc_card
    have hiR : ¬ i.1 < R := fun hlt ↦ by simp [hlt] at hc_card
    rw [hball_inl ⟨0, by omega⟩, hball_inr i k] at hball
    simp only [hiR, ↓reduceIte] at hball
    rw [hS_mem i ⟨0, hR0⟩] at hc_mem
    simp only [hiR, ↓reduceIte] at hc_mem
    by_cases hi_mid : i.1 < m - 1
    · simp only [hi_mid, ↓reduceIte] at hball hc_mem
      split_ifs at hball with hm_ev
      · have hmod_eq := cycBlock_inj_mod hR0 (by omega) (by omega) hball
        rw [Nat.mod_eq_of_lt (by omega : R - 1 < R)] at hmod_eq
        have hi_mod : i.1 % R = i.1 - R := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R]; omega)]
        dsimp only [R] at hi_mid hm_ev hi_mod hmod_eq; omega
      · have hmod_eq := cycBlock_inj_mod hR0 (by omega) (by omega) hball
        rw [Nat.mod_eq_of_lt (by omega : R - 2 < R)] at hmod_eq
        have hi_mod : i.1 % R = i.1 - R := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R]; omega)]
        dsimp only [R] at hi_mid hm_ev hi_mod hmod_eq; omega
    · simp only [hi_mid, ↓reduceIte] at hc_mem
      change (if m % 2 = 0 then 0 = 1 ∨ 0 = 2 else 0 = 1 ∨ 0 = R - 1) at hc_mem
      by_cases hmev : m % 2 = 0 <;> simp only [hmev, ↓reduceIte] at hc_mem <;> omega
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp, fun x y hcode ↦ ?_⟩
  have hcol : c x = c y := eq_color_of_rainbowCode_eq hcode
  have hball : ballOneColors G c x = ballOneColors G c y :=
    ballOneColors_eq_of_rainbowCode_eq hcode
  have hcard : (ballOneColors G c x).card = (ballOneColors G c y).card :=
    congrArg Finset.card hball
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      rw [hcard_inl u, hcard_inl v] at hcard
      have hu := u.2; have hv := v.2
      have hmod : u.1 % R = v.1 % R := congrArg Fin.val hcol
      by_cases hu0 : u.1 = 0 <;> by_cases hv0 : v.1 = 0
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · simp only [hu0, hv0, ↓reduceIte] at hcard; split_ifs at hcard <;> omega
      · simp only [hu0, hv0, ↓reduceIte] at hcard; split_ifs at hcard <;> omega
      · simp only [hu0, hv0, ↓reduceIte] at hcard
        by_cases huR : u.1 < R <;> by_cases hvR : v.1 < R
        · rw [Nat.mod_eq_of_lt huR, Nat.mod_eq_of_lt hvR] at hmod
          exact congrArg Sum.inl (Fin.ext hmod)
        · simp [huR, hvR] at hcard
        · simp [huR, hvR] at hcard
        · have hu_sub : u.1 % R = u.1 - R := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R] at hu ⊢; omega)]
          have hv_sub : v.1 % R = v.1 - R := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R] at hv ⊢; omega)]
          rw [hu_sub, hv_sub] at hmod
          exact congrArg Sum.inl (Fin.ext (by omega))
    | inr ew =>
      rcases ew with ⟨e, k⟩
      obtain ⟨i, rfl⟩ := cycleEdge_surjective hm3 e
      rw [hcard_inl u, hcard_inr i k] at hcard
      by_cases hu0 : u.1 = 0
      · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [hu_eq] at hcol hball
        exact (hinl0_ne_inr i k hcol hball).elim
      · simp only [hu0, ↓reduceIte] at hcard
        split_ifs at hcard <;> omega
  | inr ew₁ =>
    cases y with
    | inl v =>
      rcases ew₁ with ⟨e, k⟩
      obtain ⟨i, rfl⟩ := cycleEdge_surjective hm3 e
      rw [hcard_inr i k, hcard_inl v] at hcard
      by_cases hv0 : v.1 = 0
      · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
        rw [hv_eq] at hcol hball
        exact (hinl0_ne_inr i k hcol.symm hball.symm).elim
      · simp only [hv0, ↓reduceIte] at hcard
        split_ifs at hcard <;> omega
    | inr ew₂ =>
      rcases ew₁ with ⟨e₁, k₁⟩; rcases ew₂ with ⟨e₂, k₂⟩
      obtain ⟨i₁, rfl⟩ := cycleEdge_surjective hm3 e₁
      obtain ⟨i₂, rfl⟩ := cycleEdge_surjective hm3 e₂
      have hi₁ := i₁.2; have hi₂ := i₂.2
      rw [hcard_inr i₁ k₁, hcard_inr i₂ k₂] at hcard
      have hi12_eq : i₁ = i₂ := by
        by_cases h1 : i₁.1 < R <;> by_cases h2 : i₂.1 < R
        · rw [hball_inr i₁ k₁, hball_inr i₂ k₂] at hball
          simp only [h1, h2, ↓reduceIte] at hball
          have hmod := cycBlock_inj_mod hR0 (by omega) (by omega) hball
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          exact Fin.ext hmod
        · simp [h1, h2] at hcard
        · simp [h1, h2] at hcard
        · rw [hball_inr i₁ k₁, hball_inr i₂ k₂] at hball
          simp only [h1, h2, ↓reduceIte] at hball
          have hstart_eq : ∀ j : Fin m, ¬ j.1 < R →
              (if j.1 < m - 1 then cycBlock hR0 j.1 4
               else if m % 2 = 0 then cycBlock hR0 (R - 1) 4
               else cycBlock hR0 (R - 2) 4) = cycBlock hR0 (j.1 - R) 4 := fun j hjR ↦ by
            have hj := j.2
            split_ifs with hj_mid hm_ev
            · rw [← hcb_mod j.1 4, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by dsimp only [R] at hj ⊢; omega)]
            · have : j.1 - R = R - 1 := by dsimp only [R] at hj hj_mid hm_ev ⊢; omega
              rw [this]
            · have : j.1 - R = R - 2 := by dsimp only [R] at hj hj_mid hm_ev ⊢; omega
              rw [this]
          rw [hstart_eq i₁ h1, hstart_eq i₂ h2] at hball
          have hmod := cycBlock_inj_mod hR0 (by omega) (by omega) hball
          rw [Nat.mod_eq_of_lt (by dsimp only [R] at hi₁ ⊢; omega),
            Nat.mod_eq_of_lt (by dsimp only [R] at hi₂ ⊢; omega)] at hmod
          exact Fin.ext (by omega)
      subst hi12_eq
      have hsymm : (cycleEdgeEquiv hm3).symm (cycleEdge hm3 i₁) = i₁ :=
        (cycleEdgeEquiv hm3).symm_apply_apply i₁
      dsimp only [c] at hcol
      rw [hsymm] at hcol
      exact congrArg (fun k ↦ Sum.inr (cycleEdge hm3 i₁, k)) (hinj_flare i₁ hcol)

private def type1Fin {R n : ℕ} (hR : 0 < R) (a : ℕ) (k : Fin n) : Fin R :=
  ⟨(a + k.1) % R, Nat.mod_lt _ hR⟩

private def type2Fin {R n : ℕ} (hR : 0 < R) (a : ℕ) (k : Fin n) : Fin R :=
  if k.1 < n - 1 then ⟨(a + k.1) % R, Nat.mod_lt _ hR⟩ else ⟨(a + n) % R, Nat.mod_lt _ hR⟩

private def type2Set {R : ℕ} (hR : 0 < R) (a n : ℕ) : Finset (Fin R) :=
  insert ⟨(a + n) % R, Nat.mod_lt _ hR⟩ (cycBlock hR a (n - 1))

private lemma image_type1Fin {R n : ℕ} (hR : 0 < R) (a : ℕ) :
    Finset.univ.image (type1Fin (n := n) hR a) = cycBlock hR a n := by
  ext α
  simp only [type1Fin, cycBlock, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩

private lemma image_type2Fin {R n : ℕ} (hR : 0 < R) (hn : 3 ≤ n) (a : ℕ) :
    Finset.univ.image (type2Fin (n := n) hR a) = type2Set hR a n := by
  ext α
  simp only [type2Fin, type2Set, cycBlock, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    split_ifs with hk
    · exact Or.inr ⟨k.1, hk, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · refine ⟨⟨n - 1, by omega⟩, ?_⟩
      simp
    · refine ⟨⟨t, by omega⟩, ?_⟩
      simp [ht]

private lemma card_type2Set {R n : ℕ} (hR : 0 < R) (hn : 3 ≤ n) (hnR : n + 2 ≤ R) (a : ℕ) :
    (type2Set hR a n).card = n := by
  dsimp only [type2Set]
  have hnot : (⟨(a + n) % R, Nat.mod_lt _ hR⟩ : Fin R) ∉ cycBlock hR a (n - 1) := by
    intro hmem
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at ht
    have hc := add_mod_cancel_left a (by omega : t < R) (by omega : n < R) (congrArg Fin.val heq)
    omega
  rw [Finset.card_insert_of_notMem hnot, card_cycBlock hR a (by omega)]
  omega

private lemma exitSet_type2Set {R n : ℕ} (hR : 0 < R) (hn : 3 ≤ n) (hnR : n + 2 ≤ R) (a : ℕ) :
    exitSet hR (type2Set hR a n) =
      {⟨(a + (n - 2)) % R, Nat.mod_lt _ hR⟩, ⟨(a + n) % R, Nat.mod_lt _ hR⟩} := by
  ext x
  simp only [exitSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  have hn_out : (⟨((a + n) % R + 1) % R, Nat.mod_lt _ hR⟩ : Fin R) ∉ type2Set hR a n := by
    intro hmem
    rw [type2Set, Finset.mem_insert] at hmem
    rcases hmem with heq | hmem
    · have hv : (a + (n + 1)) % R = (a + n) % R := by
        have hv0 := congrArg Fin.val heq; dsimp only at hv0
        rwa [Nat.mod_add_mod, Nat.add_assoc] at hv0
      have hc := add_mod_cancel_left a (by omega : n + 1 < R) (by omega : n < R) hv
      omega
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_range] at ht
      have hv : (a + t) % R = (a + (n + 1)) % R := by
        have hv0 := congrArg Fin.val heq; dsimp only at hv0
        rwa [Nat.mod_add_mod, Nat.add_assoc] at hv0
      have hc := add_mod_cancel_left a (by omega : t < R) (by omega : n + 1 < R) hv
      omega
  have hn2_out : (⟨((a + (n - 2)) % R + 1) % R, Nat.mod_lt _ hR⟩ : Fin R) ∉ type2Set hR a n := by
    intro hmem
    rw [type2Set, Finset.mem_insert] at hmem
    rcases hmem with heq | hmem
    · have hv : (a + (n - 1)) % R = (a + n) % R := by
        have hv0 := congrArg Fin.val heq; dsimp only at hv0
        rwa [Nat.mod_add_mod, show a + (n - 2) + 1 = a + (n - 1) by omega] at hv0
      have hc := add_mod_cancel_left a (by omega : n - 1 < R) (by omega : n < R) hv
      omega
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_range] at ht
      have hv : (a + t) % R = (a + (n - 1)) % R := by
        have hv0 := congrArg Fin.val heq; dsimp only at hv0
        rwa [Nat.mod_add_mod, show a + (n - 2) + 1 = a + (n - 1) by omega] at hv0
      have hc := add_mod_cancel_left a (by omega : t < R) (by omega : n - 1 < R) hv
      omega
  constructor
  · rintro ⟨hx_in, hx_out⟩
    rw [type2Set, Finset.mem_insert] at hx_in
    rcases hx_in with rfl | hx_blk
    · exact Or.inr rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx_blk
      rw [Finset.mem_range] at ht
      by_cases ht_last : t = n - 2
      · subst ht_last; exact Or.inl rfl
      · exfalso
        refine hx_out (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨t + 1, Finset.mem_range.mpr (by omega), ?_⟩))
        ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
  · rintro (rfl | rfl)
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨n - 2, Finset.mem_range.mpr (by omega), rfl⟩), hn2_out⟩
    · exact ⟨Finset.mem_insert_self _ _, hn_out⟩

private lemma cycBlock_ne_type2Set {R n : ℕ} (hR : 0 < R) (hn : 3 ≤ n) (hnR : n + 2 ≤ R)
    (a b : ℕ) : cycBlock hR a n ≠ type2Set hR b n := by
  intro heq
  have hex := congrArg (fun T ↦ (exitSet hR T).card) heq
  rw [exitSet_cycBlock hR a (by omega) (by omega), Finset.card_singleton,
    exitSet_type2Set hR hn hnR b, Finset.card_pair] at hex
  · omega
  · intro hp
    have hc := add_mod_cancel_left b (by omega : n - 2 < R) (by omega : n < R)
      (congrArg Fin.val hp)
    omega

private lemma type2Set_inj_mod {R n : ℕ} (hR : 0 < R) (hn : 3 ≤ n) (hnR : n + 2 ≤ R)
    {a b : ℕ} (h : type2Set hR a n = type2Set hR b n) :
    a % R = b % R := by
  have hex := congrArg (exitSet hR) h
  rw [exitSet_type2Set hR hn hnR a, exitSet_type2Set hR hn hnR b] at hex
  let x := a + (n - 2)
  let y := b + (n - 2)
  have hx_mem : (⟨x % R, Nat.mod_lt _ hR⟩ : Fin R) ∈
      ({⟨y % R, Nat.mod_lt _ hR⟩, ⟨(y + 2) % R, Nat.mod_lt _ hR⟩} : Finset (Fin R)) := by
    have h1 : (⟨x % R, Nat.mod_lt _ hR⟩ : Fin R) ∈
        ({⟨(a + (n - 2)) % R, Nat.mod_lt _ hR⟩, ⟨(a + n) % R, Nat.mod_lt _ hR⟩} :
          Finset (Fin R)) := Finset.mem_insert_self _ _
    rw [hex] at h1
    simpa [y, show b + n = b + (n - 2) + 2 by omega] using h1
  have hx2_mem : (⟨(x + 2) % R, Nat.mod_lt _ hR⟩ : Fin R) ∈
      ({⟨y % R, Nat.mod_lt _ hR⟩, ⟨(y + 2) % R, Nat.mod_lt _ hR⟩} : Finset (Fin R)) := by
    have h1 : (⟨(x + 2) % R, Nat.mod_lt _ hR⟩ : Fin R) ∈
        ({⟨(a + (n - 2)) % R, Nat.mod_lt _ hR⟩, ⟨(a + n) % R, Nat.mod_lt _ hR⟩} :
          Finset (Fin R)) := by
      have : x + 2 = a + n := by dsimp only [x]; omega
      rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hex] at h1
    simpa [y, show b + n = b + (n - 2) + 2 by omega] using h1
  rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff] at hx_mem hx2_mem
  dsimp only at hx_mem hx2_mem
  have hxy_mod : x % R = y % R := by
    rcases hx_mem with hx_eq | hx_sh
    · exact hx_eq
    · rcases hx2_mem with hx2_eq | hx2_sh
      · exfalso
        have hstep : (y + 4) % R = y % R := by
          calc (y + 4) % R = ((y + 2) + 2) % R := by ring_nf
            _ = ((y + 2) % R + 2) % R := by rw [Nat.mod_add_mod]
            _ = (x % R + 2) % R := by rw [← hx_sh]
            _ = (x + 2) % R := by rw [Nat.mod_add_mod]
            _ = y % R := hx2_eq
        have hc := add_mod_cancel_left y (by omega : 4 < R) hR (by simpa using hstep)
        omega
      · have h2 : (2 + x % R) % R = (2 + y % R) % R := by
          simpa [Nat.mod_add_mod, Nat.add_comm] using hx2_sh
        exact add_mod_cancel_left 2 (Nat.mod_lt x hR) (Nat.mod_lt y hR) h2
  have hab : ((n - 2) + a % R) % R = ((n - 2) + b % R) % R := by
    simpa [x, y, Nat.add_comm, Nat.add_mod_mod] using hxy_mod
  exact add_mod_cancel_left (n - 2) (Nat.mod_lt a hR) (Nat.mod_lt b hR) hab

private lemma rvcl_edgeCorona_cycleGraph_le_regime3_ge3 {m n : ℕ} (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hhi : n ≤ (m + 1) / 2 - 2) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) ≤ (m + 1) / 2 := by
  classical
  let R := (m + 1) / 2
  have hnR : n + 2 ≤ R := by dsimp only [R] at hhi ⊢; omega
  have hR5 : 5 ≤ R := by omega
  have hR0 : 0 < R := by omega
  have hm3 : 3 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  let flareFn : Fin m → Fin n → Fin R := fun i k ↦
    if m % 2 = 1 ∧ i.1 = R - 2 then type2Fin hR0 (R - 2) k
    else if m % 2 = 1 ∧ i.1 = m - 1 then type1Fin hR0 (R - 2) k
    else if i.1 < R then type1Fin hR0 i.1 k
    else type2Fin hR0 (i.1 % R) k
  let c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin R := fun x ↦ match x with
    | .inl u => ⟨u.1 % R, Nat.mod_lt _ hR0⟩
    | .inr (e, k) => flareFn ((cycleEdgeEquiv hm3).symm e) k
  have hrvp : IsRainbowVertexColoring
      (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c :=
    isRainbowVertexColoring_edgeCorona_cycleGraph_of_mod hm4 le_rfl _ fun _ ↦ rfl
  let S : Fin m → Finset (Fin R) := fun i ↦
    if m % 2 = 1 ∧ i.1 = R - 2 then type2Set hR0 (R - 2) n
    else if m % 2 = 1 ∧ i.1 = m - 1 then cycBlock hR0 (R - 2) n
    else if i.1 < R then cycBlock hR0 i.1 n
    else type2Set hR0 (i.1 % R) n
  have hS_img : ∀ i : Fin m,
      Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm3 i, k))) = S i := fun i ↦ by
    have hsymm : (cycleEdgeEquiv hm3).symm (cycleEdge hm3 i) = i :=
      (cycleEdgeEquiv hm3).symm_apply_apply i
    have heq_fn : (fun k : Fin n ↦ c (.inr (cycleEdge hm3 i, k))) = flareFn i := by
      ext k; simp [c, hsymm]
    rw [heq_fn]
    dsimp only [flareFn, S]
    split_ifs
    · exact image_type2Fin hR0 hn (R - 2)
    · exact image_type1Fin hR0 (R - 2)
    · exact image_type1Fin hR0 i.1
    · exact image_type2Fin hR0 hn (i.1 % R)
  have hS_card : ∀ i : Fin m, (S i).card = n := fun i ↦ by
    dsimp only [S]
    split_ifs
    · exact card_type2Set hR0 hn hnR (R - 2)
    · exact card_cycBlock hR0 (R - 2) (by omega)
    · exact card_cycBlock hR0 i.1 (by omega)
    · exact card_type2Set hR0 hn hnR (i.1 % R)
  let tag : Fin m → Bool × ℕ := fun i ↦
    if m % 2 = 1 ∧ i.1 = R - 2 then (false, R - 2)
    else if m % 2 = 1 ∧ i.1 = m - 1 then (true, R - 2)
    else if i.1 < R then (true, i.1)
    else (false, i.1 % R)
  have htag_inj : Function.Injective tag := fun i j hij ↦ by
    have hi := i.2; have hj := j.2
    have hmod_sub : ∀ k : Fin m, ¬ k.1 < R → k.1 % R = k.1 - R := fun k hge ↦ by
      have hk := k.2
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R] at hk ⊢; omega)]
    have htag_true : ∀ k : Fin m, (tag k).1 = true →
        (k.1 < R ∧ ¬ (m % 2 = 1 ∧ k.1 = R - 2) ∧ (tag k).2 = k.1) ∨
        (m % 2 = 1 ∧ k.1 = m - 1 ∧ (tag k).2 = R - 2) := fun k ht ↦ by
      dsimp only [tag] at ht ⊢
      by_cases h1 : m % 2 = 1 ∧ k.1 = R - 2
      · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h1).elim)] at ht; cases ht
      · rw [ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim)] at ht ⊢
        by_cases h2 : m % 2 = 1 ∧ k.1 = m - 1
        · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h2).elim)]
          exact Or.inr ⟨h2.1, h2.2, rfl⟩
        · rw [ite_eq_right_iff.mpr (fun hy ↦ (h2 hy).elim)] at ht ⊢
          by_cases h3 : k.1 < R
          · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h3).elim)]
            exact Or.inl ⟨h3, h1, rfl⟩
          · rw [ite_eq_right_iff.mpr (fun hy ↦ (h3 hy).elim)] at ht; cases ht
    have htag_false : ∀ k : Fin m, (tag k).1 = false →
        (m % 2 = 1 ∧ k.1 = R - 2 ∧ (tag k).2 = R - 2) ∨
        (¬ k.1 < R ∧ ¬ (m % 2 = 1 ∧ k.1 = m - 1) ∧ (tag k).2 = k.1 - R) := fun k hf ↦ by
      dsimp only [tag] at hf ⊢
      by_cases h1 : m % 2 = 1 ∧ k.1 = R - 2
      · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h1).elim)]
        exact Or.inl ⟨h1.1, h1.2, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim)] at hf ⊢
        by_cases h2 : m % 2 = 1 ∧ k.1 = m - 1
        · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h2).elim)] at hf; cases hf
        · rw [ite_eq_right_iff.mpr (fun hy ↦ (h2 hy).elim)] at hf ⊢
          by_cases h3 : k.1 < R
          · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h3).elim)] at hf; cases hf
          · rw [ite_eq_right_iff.mpr (fun hy ↦ (h3 hy).elim)]
            exact Or.inr ⟨h3, h2, hmod_sub k h3⟩
    have hb : (tag i).1 = (tag j).1 := congrArg Prod.fst hij
    have hs : (tag i).2 = (tag j).2 := congrArg Prod.snd hij
    cases hbi : (tag i).1
    · have hbj : (tag j).1 = false := hb.symm.trans hbi
      rcases htag_false i hbi with ⟨hmi, hi_eq, hsi⟩ | ⟨hiR, hi_ne, hsi⟩ <;>
        rcases htag_false j hbj with ⟨hmj, hj_eq, hsj⟩ | ⟨hjR, hj_ne, hsj⟩
      · exact Fin.ext (by omega)
      · dsimp only [R] at hj hmi hj_ne hs hsi hsj; omega
      · dsimp only [R] at hi hmj hi_ne hs hsi hsj; omega
      · exact Fin.ext (by omega)
    · have hbj : (tag j).1 = true := hb.symm.trans hbi
      rcases htag_true i hbi with ⟨hiR, hi_ne, hsi⟩ | ⟨hmi, hi_eq, hsi⟩ <;>
        rcases htag_true j hbj with ⟨hjR, hj_ne, hsj⟩ | ⟨hmj, hj_eq, hsj⟩
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
  let tagSet : Bool × ℕ → Finset (Fin R) := fun p ↦
    if p.1 then cycBlock hR0 p.2 n else type2Set hR0 p.2 n
  have hS_tag : ∀ i : Fin m, (tag i).2 < R ∧ S i = tagSet (tag i) := fun i ↦ by
    dsimp only [tag, S, tagSet]
    by_cases h1 : m % 2 = 1 ∧ i.1 = R - 2
    · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h1).elim),
        ite_eq_left_iff.mpr (fun hno ↦ (hno h1).elim)]
      exact ⟨by omega, rfl⟩
    · rw [ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim),
        ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim)]
      by_cases h2 : m % 2 = 1 ∧ i.1 = m - 1
      · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h2).elim),
          ite_eq_left_iff.mpr (fun hno ↦ (hno h2).elim)]
        exact ⟨by omega, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun hy ↦ (h2 hy).elim),
          ite_eq_right_iff.mpr (fun hy ↦ (h2 hy).elim)]
        by_cases h3 : i.1 < R
        · rw [ite_eq_left_iff.mpr (fun hno ↦ (hno h3).elim),
            ite_eq_left_iff.mpr (fun hno ↦ (hno h3).elim)]
          exact ⟨h3, rfl⟩
        · rw [ite_eq_right_iff.mpr (fun hy ↦ (h3 hy).elim),
            ite_eq_right_iff.mpr (fun hy ↦ (h3 hy).elim)]
          exact ⟨Nat.mod_lt _ hR0, rfl⟩
  have hS_inj : Function.Injective S := fun i j hij ↦ by
    obtain ⟨hi_lt, hSi⟩ := hS_tag i
    obtain ⟨hj_lt, hSj⟩ := hS_tag j
    rw [hSi, hSj] at hij
    dsimp only [tagSet] at hij
    apply htag_inj
    cases hb1 : (tag i).1 <;> cases hb2 : (tag j).1 <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hij
    · have hm_eq := type2Set_inj_mod hR0 hn hnR hij
      rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hm_eq
      exact Prod.ext (hb1.trans hb2.symm) hm_eq
    · exact (cycBlock_ne_type2Set hR0 hn hnR _ _ hij.symm).elim
    · exact (cycBlock_ne_type2Set hR0 hn hnR _ _ hij).elim
    · have hm_eq := cycBlock_inj_mod hR0 (by omega) (by omega) hij
      rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hm_eq
      exact Prod.ext (hb1.trans hb2.symm) hm_eq
  have hmem_cb : ∀ (a L t : ℕ), t < L →
      (⟨(a + t) % R, Nat.mod_lt _ hR0⟩ : Fin R) ∈ cycBlock hR0 a L := fun a L t ht ↦
    Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
  have hmem_t2 : ∀ (a t : ℕ), t < n - 1 →
      (⟨(a + t) % R, Nat.mod_lt _ hR0⟩ : Fin R) ∈ type2Set hR0 a n := fun a t ht ↦
    Finset.mem_insert_of_mem (hmem_cb a (n - 1) t ht)
  have hsub : ∀ i : Fin m, c (.inl i) ∈ S i ∧ c (.inl (shiftFin i 1)) ∈ S i := fun i ↦ by
    have hi := i.2
    have hsh : (shiftFin i 1).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
      rw [val_shiftFin]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.1 + 1 = m by omega, Nat.mod_self]
    dsimp only [S, c]
    split_ifs with h1 h2 h3
    · have hsh_eq : (shiftFin i 1).1 = R - 1 := by
        rw [hsh, ite_eq_left_iff.mpr (fun hno ↦ (hno (by dsimp only [R] at h1; omega)).elim)]
        omega
      refine ⟨?_, ?_⟩
      · convert hmem_t2 (R - 2) 0 (by omega) using 1; ext; simp [h1.2]
      · convert hmem_t2 (R - 2) 1 (by omega) using 1
        ext; simp [hsh_eq, show R - 2 + 1 = R - 1 by omega]
    · have hsh_eq : (shiftFin i 1).1 = 0 := by
        rw [hsh, ite_eq_right_iff.mpr (fun hlt ↦ by omega)]
      have hi_mod : i.1 % R = (R - 2 + 0) % R := by
        rw [h2.2, Nat.add_zero, show m - 1 = (R - 2) + R by dsimp only [R] at h2 ⊢; omega,
          Nat.add_mod_right]
      have h0_mod : (shiftFin i 1).1 % R = (R - 2 + 2) % R := by
        rw [hsh_eq, Nat.zero_mod, show R - 2 + 2 = R by omega, Nat.mod_self]
      exact ⟨by convert hmem_cb (R - 2) n 0 (by omega) using 1; exact Fin.ext hi_mod,
        by convert hmem_cb (R - 2) n 2 (by omega) using 1; exact Fin.ext h0_mod⟩
    · have hsh_eq : (shiftFin i 1).1 = i.1 + 1 := by
        rw [hsh, ite_eq_left_iff.mpr (fun hno ↦ (hno (by dsimp only [R] at h3; omega)).elim)]
      refine ⟨by simpa using hmem_cb i.1 n 0 (by omega),
        by convert hmem_cb i.1 n 1 (by omega) using 1; ext; simp [hsh_eq]⟩
    · refine ⟨by simpa using hmem_t2 (i.1 % R) 0 (by omega), ?_⟩
      by_cases hlast : i.1 + 1 < m
      · have hsh_eq : (shiftFin i 1).1 % R = (i.1 % R + 1) % R := by
          rw [hsh, ite_eq_left_iff.mpr (fun hno ↦ (hno hlast).elim), Nat.mod_add_mod]
        convert hmem_t2 (i.1 % R) 1 (by omega) using 1; exact Fin.ext hsh_eq
      · have hi_end : i.1 = m - 1 := by omega
        have hm_ev : m % 2 = 0 := by omega
        have hsh_eq : (shiftFin i 1).1 % R = (i.1 % R + 1) % R := by
          rw [hsh, ite_eq_right_iff.mpr (fun hlt ↦ (hlast hlt).elim), Nat.zero_mod,
            Nat.mod_add_mod, hi_end, show m - 1 + 1 = 2 * R by dsimp only [R]; omega,
            Nat.mul_mod_left]
        convert hmem_t2 (i.1 % R) 1 (by omega) using 1; exact Fin.ext hsh_eq
  have hnot_cb : ∀ (a L s : ℕ), L ≤ s → s < R →
      (⟨(a + s) % R, Nat.mod_lt _ hR0⟩ : Fin R) ∉ cycBlock hR0 a L := fun a L s hLs hsR hmem ↦ by
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at ht
    have hc := add_mod_cancel_left a (by omega : t < R) hsR (congrArg Fin.val heq)
    omega
  have hnot_t2 : ∀ (a s : ℕ), n - 1 ≤ s → s ≠ n → s < R →
      (⟨(a + s) % R, Nat.mod_lt _ hR0⟩ : Fin R) ∉ type2Set hR0 a n :=
      fun a s hlo hne hsR hmem ↦ by
    rw [type2Set, Finset.mem_insert] at hmem
    rcases hmem with heq | hblk
    · exact hne (add_mod_cancel_left a hsR (by omega : n < R) (congrArg Fin.val heq))
    · exact hnot_cb a (n - 1) s hlo hsR hblk
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp,
    injective_rainbowCode_of_flareSets hm3 hS_img hS_card hS_inj hsub ?_⟩
  suffices hlt_sep : ∀ u v : Fin m, u.1 < v.1 → u.1 % R = v.1 % R →
      S (prevFin hm3 u) ∪ S u ≠ S (prevFin hm3 v) ∪ S v by
    intro u v huv hcol heq
    have hmod : u.1 % R = v.1 % R := congrArg Fin.val hcol
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · exact hlt_sep u v hlt hmod heq
    · exact hlt_sep v u hgt hmod.symm heq.symm
  intro u v hlt hmod heq
  have hu := u.2; have hv := v.2
  have hv_eq : v.1 = u.1 + R := by
    have hu_lt : u.1 < R := by
      by_contra hge
      have h1 : u.1 % R = u.1 - R := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R] at hu ⊢; omega)]
      have h2 : v.1 % R = v.1 - R := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [R] at hv ⊢; omega)]
      omega
    rw [Nat.mod_eq_of_lt hu_lt] at hmod
    by_cases hvR : v.1 < R
    · rw [Nat.mod_eq_of_lt hvR] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by dsimp only [R] at hv ⊢; omega)] at hmod
      omega
  have hu_lo : u.1 < m - R := by omega
  have hprev_v : (prevFin hm3 v).1 = u.1 + R - 1 := by
    rw [val_prevFin, hv_eq, show u.1 + R + m - 1 = (u.1 + R - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  by_cases hu0 : u.1 = 0
  · let α : Fin R := ⟨(0 + (n - 1)) % R, Nat.mod_lt _ hR0⟩
    have hα_in : α ∈ S (prevFin hm3 u) ∪ S u := by
      refine Finset.mem_union_right _ ?_
      have hSu : S u = cycBlock hR0 0 n := by
        dsimp only [S]
        simp [hu0, show 0 ≠ R - 2 by omega, show 0 ≠ m - 1 by omega, hR0]
      rw [hSu]; exact hmem_cb 0 n (n - 1) (by omega)
    rw [heq, Finset.mem_union] at hα_in
    have hSpv : S (prevFin hm3 v) = cycBlock hR0 (R - 1) n := by
      dsimp only [S]
      simp [hprev_v, hu0, show R - 1 ≠ R - 2 by omega,
        show R - 1 ≠ m - 1 by dsimp only [R]; omega, show R - 1 < R by omega]
    have hSv : S v = type2Set hR0 0 n := by
      dsimp only [S]
      simp [hv_eq, hu0, show R ≠ R - 2 by omega,
        show R ≠ m - 1 by dsimp only [R]; omega]
    rw [hSpv, hSv] at hα_in
    rcases hα_in with h1 | h2
    · have hα_eq : α = ⟨(R - 1 + n) % R, Nat.mod_lt _ hR0⟩ := by
        ext; dsimp only [α]
        rw [Nat.zero_add, show R - 1 + n = (n - 1) + R by omega, Nat.add_mod_right]
      exact hnot_cb (R - 1) n n le_rfl (by omega) (hα_eq ▸ h1)
    · exact hnot_t2 0 (n - 1) le_rfl (by omega) (by omega) h2
  · have hprev_u : (prevFin hm3 u).1 = u.1 - 1 := by
      rw [val_prevFin, show u.1 + m - 1 = (u.1 - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    by_cases hspec : m % 2 = 1 ∧ u.1 = R - 2
    · let α : Fin R := ⟨(R - 2 + n) % R, Nat.mod_lt _ hR0⟩
      have hα_in : α ∈ S (prevFin hm3 u) ∪ S u := by
        refine Finset.mem_union_right _ ?_
        have hSu : S u = type2Set hR0 (R - 2) n := by
          dsimp only [S]; simp [hspec.1, hspec.2]
        rw [hSu]; exact Finset.mem_insert_self _ _
      rw [heq, Finset.mem_union] at hα_in
      have hv_end : v.1 = m - 1 := by dsimp only [R] at hspec hv_eq ⊢; omega
      have hpv_val : (prevFin hm3 v).1 = 2 * R - 3 := by
        dsimp only [R] at hspec hprev_v ⊢; omega
      have hSpv : S (prevFin hm3 v) = type2Set hR0 (R - 3) n := by
        dsimp only [S]
        have hpv_mod : (2 * R - 3) % R = R - 3 := by
          rw [show 2 * R - 3 = (R - 3) + R by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp [hpv_val, show 2 * R - 3 ≠ R - 2 by omega,
          show 2 * R - 3 ≠ m - 1 by dsimp only [R] at hspec ⊢; omega,
          show ¬ 2 * R - 3 < R by omega, hpv_mod]
      have hSv : S v = cycBlock hR0 (R - 2) n := by
        dsimp only [S]; simp [hspec.1, hv_end, show m - 1 ≠ R - 2 by dsimp only [R]; omega]
      rw [hSpv, hSv] at hα_in
      rcases hα_in with h1 | h2
      · have hα_eq : α = ⟨(R - 3 + (n + 1)) % R, Nat.mod_lt _ hR0⟩ := by
          ext; dsimp only [α]; congr 1; omega
        exact hnot_t2 (R - 3) (n + 1) (by omega) (by omega) (by omega) (hα_eq ▸ h1)
      · exact hnot_cb (R - 2) n n le_rfl (by omega) h2
    · let α : Fin R := ⟨(u.1 + n) % R, Nat.mod_lt _ hR0⟩
      have hα_in : α ∈ S (prevFin hm3 v) ∪ S v := by
        refine Finset.mem_union_right _ ?_
        have hv_ne_end : ¬ (m % 2 = 1 ∧ v.1 = m - 1) := fun ⟨hm1, hve⟩ ↦
          hspec ⟨hm1, by dsimp only [R] at hm1 hv_eq hve ⊢; omega⟩
        have hv_mod : v.1 % R = u.1 := by
          rw [hv_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp only [R] at hu_lo ⊢; omega)]
        have hSv : S v = type2Set hR0 u.1 n := by
          dsimp only [S]
          rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ (hv_ne_end h).elim),
            ite_eq_right_iff.mpr (fun h ↦ by omega), hv_mod]
        rw [hSv]; exact Finset.mem_insert_self _ _
      rw [← heq, Finset.mem_union] at hα_in
      have hu_ltR : u.1 < R := by dsimp only [R] at hu_lo ⊢; omega
      have hSpu : S (prevFin hm3 u) = cycBlock hR0 (u.1 - 1) n := by
        dsimp only [S]
        have hpu_not_spec : ¬ (m % 2 = 1 ∧ u.1 - 1 = R - 2) := fun ⟨hm1, hpue⟩ ↦ by
          dsimp only [R] at hm1 hu_lo hpue; omega
        rw [hprev_u, ite_eq_right_iff.mpr (fun h ↦ (hpu_not_spec h).elim),
          ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ by dsimp only [R] at hu_ltR h; omega),
          ite_eq_left_iff.mpr (fun hno ↦ (hno (by omega)).elim)]
      have hSu : S u = cycBlock hR0 u.1 n := by
        dsimp only [S]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hspec h).elim),
          ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ by dsimp only [R] at hu_ltR h; omega),
          ite_eq_left_iff.mpr (fun hno ↦ (hno hu_ltR).elim)]
      rw [hSpu, hSu] at hα_in
      rcases hα_in with h1 | h2
      · have hα_eq : α = ⟨(u.1 - 1 + (n + 1)) % R, Nat.mod_lt _ hR0⟩ := by
          ext; dsimp only [α]; congr 1; omega
        exact hnot_cb (u.1 - 1) n (n + 1) (by omega) (by omega) (hα_eq ▸ h1)
      · exact hnot_cb u.1 n n le_rfl (by omega) h2

private lemma rvcl_edgeCorona_cycleGraph_le_regime3 {m n : ℕ} (hm : 5 ≤ m) (hn : 2 ≤ n)
    (hhi : n ≤ (m + 1) / 2 - 2) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) ≤ (m + 1) / 2 := by
  by_cases hn2 : n = 2
  · subst hn2
    have hm7 : 7 ≤ m := by omega
    by_cases hm78 : m = 7 ∨ m = 8
    · rcases hm78 with rfl | rfl
      · exact rvcl_cycleGraph_seven_two_le
      · exact rvcl_cycleGraph_eight_two_le
    · exact rvcl_edgeCorona_cycleGraph_le_regime3_two (by omega)
  · exact rvcl_edgeCorona_cycleGraph_le_regime3_ge3 hm (by omega) hhi

end Regime3

/-! ### 2. Main Cycle Locating Theorem (Theorem 12) -/

section MainTheorem

/-- Fin-indexed specialization of `rvcl_edgeCorona_cycleGraph_completeGraph`:
exact locating rainbow connection number `rvcl (C_m ⋄ K_n)` for `3 ≤ m` and `2 ≤ n`. -/
theorem rvcl_edgeCorona_cycleGraphFin {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) =
      if m = 3 ∨ m - 1 ≤ n then n + 1
      else if (m + 1) / 2 - 1 ≤ n then max ((m + 1) / 2 + 1) (n + 2)
      else (m + 1) / 2 := by
  split_ifs with h1 h2
  · have hmn : m ≤ n + 1 := by omega
    exact le_antisymm (rvcl_edgeCorona_cycleGraph_le_regime1 hm hn hmn)
      (le_rvcl_edgeCorona_cycleGraph_regime1 hm hn)
  · have hm4 : 4 ≤ m := by omega
    have hhi : n < m - 1 := by omega
    refine le_antisymm (rvcl_edgeCorona_cycleGraph_le_regime2 hm4 hn h2 hhi) ?_
    have hmax : max ((m + 1) / 2 + 1) (n + 2) = n + 2 := Nat.max_eq_right (by omega)
    rw [hmax]
    exact le_rvcl_edgeCorona_cycleGraph_of_add_one_lt hm4 (by omega)
  · have hm5 : 5 ≤ m := by omega
    have hhi : n ≤ (m + 1) / 2 - 2 := by omega
    exact le_antisymm (rvcl_edgeCorona_cycleGraph_le_regime3 hm5 hn hhi)
      (le_rvcl_edgeCorona_cycleGraph_regime3 hm5 hn)

/-- Exact locating rainbow connection number `rvcl (C_m ⋄ K_n)` for `cycleGraph m` (`3 ≤ m`) and
any finite complete graph `completeGraph W` of order `n = Fintype.card W ≥ 2`. -/
theorem rvcl_edgeCorona_cycleGraph_completeGraph {W : Type*} [Fintype W] {m : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ Fintype.card W) :
    rvcl (edgeCorona (cycleGraph m) (completeGraph W)) =
      if m = 3 ∨ m - 1 ≤ Fintype.card W then Fintype.card W + 1
      else if (m + 1) / 2 - 1 ≤ Fintype.card W then
        max ((m + 1) / 2 + 1) (Fintype.card W + 2)
      else (m + 1) / 2 := by
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let isoH : completeGraph W ≃g completeGraph (Fin (Fintype.card W)) :=
    { toEquiv := eW
      map_rel_iff' := by simp [eW.injective.eq_iff] }
  rw [Iso.rvcl_eq (edgeCoronaCongr Iso.refl isoH)]
  exact rvcl_edgeCorona_cycleGraphFin hm hn

end MainTheorem

end Papers.arxiv_2410_09304
