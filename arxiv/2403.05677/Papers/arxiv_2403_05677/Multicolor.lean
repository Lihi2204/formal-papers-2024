module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05677.Defs
public import PaperLib.Combinatorics.Configuration.AffinePlane

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multicolor Ramsey Numbers of Balanced Double Stars

This module formalizes the multicolor (complete-host) Ramsey results from Sections 1 and 2 of
Bal, DeBiasio, and Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars*
(`arXiv:2403.05677v1`), under standard Lean axioms.

## Main declarations

- **Affine-plane blowup lower bound**:
  - `Papers.arxiv_2403_05677.affinePlane_blowup_ramsey_lower`
  - `Papers.arxiv_2403_05677.example_path_i`
  - `Papers.arxiv_2403_05677.example_path_i_doubleStar`
- **Balanced-bipartite lower bound (disproof and connectedness repair)**:
  - `Papers.arxiv_2403_05677.example_path_ii_refuted`
  - `Papers.arxiv_2403_05677.example_path_ii_repaired`
  - `Papers.arxiv_2403_05677.example_path_ii_doubleStar`
- **Average-degree subgraph lemma, Erdős–Sós special case, and baseline bounds**:
  - `Papers.arxiv_2403_05677.lem_avdeg`
  - `Papers.arxiv_2403_05677.obs_ES`
  - `Papers.arxiv_2403_05677.eq_bounds`
- **Degree-partition analysis, Cauchy–Schwarz double-star bound, and main upper bound**:
  - `Papers.arxiv_2403_05677.obs_SL`
  - `Papers.arxiv_2403_05677.lemma_emptyLall`
  - `Papers.arxiv_2403_05677.cauchy_schwarz_doubleStar`
  - `Papers.arxiv_2403_05677.thm_main1`

## Source correspondence

`main.tex` (`arXiv:2403.05677v1`):
- Section 1 (`L226–272`): `eq_bounds`, `example_path_i`, `example_path_ii_refuted`,
  `example_path_ii_repaired`, `obs_ES`, `lem_avdeg`, `thm_main1`.
- Section 2 (`L406–456`): `obs_SL`, `lemma_emptyLall`, `cauchy_schwarz_doubleStar`, `thm_main1`.
- Section 4 (`L725`): `affinePlane_blowup_ramsey_lower`.

## Formalization notes

In Example 1.2(ii) (`main.tex:235`), omitting connectedness allows `G = ⊥` on `2n + 2` vertices,
for which `R_r(G) = 2n + 2 < (r - 1)(2n) + 1` at `r = 3, n = 1` (`example_path_ii_refuted`).
Adding `G.Connected` restores the bound (`example_path_ii_repaired`). Moreover, the cyclic range
`X_{i+r} ∪ ... ∪ X_{i+2r-2}` in the proof (`main.tex:242`) has a `+1` endpoint typo; the
edge-disjoint decomposition uses `r - 2` target blocks `X_{i+r} ∪ ... ∪ X_{i+2r-3}`.
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

/-! ### 1. General Affine-Plane Blowup and Example 1.2(i) -/

section AffinePlaneBlowup

private lemma lt_edgeRamseyNumber_of_topEdgeLabeling {V W : Type*} [Fintype V] [Finite W]
    {r N : ℕ} {G : SimpleGraph W} (hcard : Fintype.card V = N)
    (C : TopEdgeLabeling V (Fin r)) (hfree : ∀ c : Fin r, ¬ (G ⊑ C.labelGraph c)) :
    N < edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  by_contra hle
  push Not at hle
  have hram : (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin r ↦ G) :=
    edgeRamseyNumber_le_iff.mp hle
  let e : Fin N ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let C' : TopEdgeLabeling (Fin N) (Fin r) := C.pullback e.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hle_c : C'.labelGraph c ⊑ C.labelGraph c :=
    Copy.isContained_labelGraph_pullback
      ⟨⟨e, fun {x y} hxy ↦ by simpa [top_adj] using e.injective.ne hxy⟩, e.injective⟩ C c
  exact hfree c (hc.trans hle_c)

/-- General affine-plane blowup lower bound: if an affine plane of order `r - 1` exists and
`r - 1 ∣ k`, then every connected graph `G` on `k + 2` vertices satisfies
`(r - 1) * k + 2 ≤ R_r(G)`. -/
theorem affinePlane_blowup_ramsey_lower {r k : ℕ} {P L : Type*} [Membership P L] [Finite P]
    [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1) (hdiv : r - 1 ∣ k)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 2 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype (Configuration.Direction P L) := Fintype.ofFinite _
  have h2q : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  have hr3 : 3 ≤ r := by omega
  have hcardDir : Fintype.card (Configuration.Direction P L) = r := by
    rw [← Nat.card_eq_fintype_card, Configuration.AffinePlane.card_direction_eq, hord]
    omega
  let eDir : Configuration.Direction P L ≃ Fin r := Fintype.equivFinOfCardEq hcardDir
  obtain ⟨m, hm⟩ := hdiv
  obtain ⟨p₀⟩ : Nonempty P := (Configuration.AffinePlane.nontrivial_points P L).to_nonempty
  obtain ⟨d₀⟩ : Nonempty (Configuration.Direction P L) :=
    (Configuration.AffinePlane.instNontrivialDirection (P := P) (L := L)).to_nonempty
  let sz : P → ℕ := fun p ↦ if p = p₀ then m + 1 else m
  let V := Σ p : P, Fin (sz p)
  have hcardV : Fintype.card V = (r - 1) * k + 1 := by
    have hP : Fintype.card P = (r - 1) ^ 2 := by
      rw [Configuration.AffinePlane.fintypeCard_points_eq P L, hord]
    have hsum : ∑ p : P, sz p = Fintype.card P * m + 1 := by
      calc
        ∑ p : P, sz p = ∑ p : P, (m + if p = p₀ then 1 else 0) :=
          Finset.sum_congr rfl fun p _ ↦ by
            by_cases hp : p = p₀ <;> simp [sz, hp]
        _ = (∑ _p : P, m) + ∑ p : P, (if p = p₀ then 1 else 0) := Finset.sum_add_distrib
        _ = Fintype.card P * m + 1 := by simp [Finset.sum_const]
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [hsum, hP, hm]
    ring
  let col : V → V → Configuration.Direction P L := fun u v ↦
    if h : u.1 = v.1 then d₀
    else Configuration.directionOf P
      (Configuration.AffinePlane.existsUnique_line (L := L) h).choose
  have hcol_symm : ∀ u v : V, col u v = col v u := by
    intro u v
    by_cases h : u.1 = v.1
    · dsimp only [col]
      split_ifs <;> first | rfl | exact absurd h.symm ‹_›
    · have h' : v.1 ≠ u.1 := Ne.symm h
      simp only [col, h, h', ↓reduceDIte]
      congr 1
      have hspec₁ := (Configuration.AffinePlane.existsUnique_line (L := L) h).choose_spec
      have hspec₂ := (Configuration.AffinePlane.existsUnique_line (L := L) h').choose_spec
      exact ((Configuration.AffinePlane.existsUnique_line (L := L) h).unique
        hspec₁.1 ⟨hspec₂.1.2, hspec₂.1.1⟩)
  let C₀ : TopEdgeLabeling V (Configuration.Direction P L) :=
    EdgeLabeling.mk (fun u v _ ↦ col u v) (fun u v _ ↦ hcol_symm v u)
  let C : TopEdgeLabeling V (Fin r) := C₀.compRight eDir
  have hlt := lt_edgeRamseyNumber_of_topEdgeLabeling (G := G) hcardV C fun c hsub ↦ by
    have hlg : C.labelGraph c = C₀.labelGraph (eDir.symm c) := by
      simpa [C] using C₀.labelGraph_compRight_of_injective eDir.injective (eDir.symm c)
    rw [hlg] at hsub
    set d : Configuration.Direction P L := eDir.symm c
    obtain ⟨f⟩ := hsub
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w₀⟩ := hneW
    let l₀ : L := Configuration.parallelThrough (f w₀).1 d
    have hstep : ∀ {u v : V}, (C₀.labelGraph d).Adj u v →
        u.1 ∈ l₀ → v.1 ∈ l₀ := by
      intro u v huv hu
      obtain ⟨_, hcol_eq⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      have hcol_eq' : col u v = d := by simpa [C₀, EdgeLabeling.get_mk] using hcol_eq
      by_cases hpt : u.1 = v.1
      · exact hpt ▸ hu
      · simp only [col, hpt, ↓reduceDIte] at hcol_eq'
        set l := (Configuration.AffinePlane.existsUnique_line (L := L) hpt).choose
        have hspec := (Configuration.AffinePlane.existsUnique_line (L := L) hpt).choose_spec
        have hpar : l = l₀ := by
          have hl₀_eq : l₀ = Configuration.parallelThrough u.1 d :=
            (Configuration.eq_parallelThrough_iff.mpr
              ⟨hu, Configuration.directionOf_parallelThrough _ _⟩)
          rw [hl₀_eq]
          exact Configuration.eq_parallelThrough_iff.mpr ⟨hspec.1.1, hcol_eq'⟩
        exact hpar ▸ hspec.1.2
    have hwalk : ∀ {w₁ w₂ : W}, G.Walk w₁ w₂ → (f w₁).1 ∈ l₀ → (f w₂).1 ∈ l₀ := by
      intro w₁ w₂ p
      induction p with
      | nil => exact id
      | cons hadj _ ih =>
        intro hmem
        exact ih (hstep (f.toHom.map_rel hadj) hmem)
    let fiber : Finset V := Finset.univ.filter fun v ↦ v.1 ∈ l₀
    have hmaps : ∀ w : W, f w ∈ fiber := fun w ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwalk (hG w₀ w).some (Configuration.mem_parallelThrough _ _)⟩
    have hcard_le : Fintype.card W ≤ fiber.card := by
      calc
        Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ f.injective).symm
        _ ≤ fiber.card := Finset.card_le_card fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨w, -, rfl⟩
          exact hmaps w
    have hline_card : (Finset.univ.filter fun p : P ↦ p ∈ l₀).card = r - 1 := by
      have hpt := Configuration.AffinePlane.pointCount_eq (P := P) l₀
      rw [hord] at hpt
      have hnc : (Finset.univ.filter fun p : P ↦ p ∈ l₀).card =
          Fintype.card {p : P // p ∈ l₀} := by
        rw [Fintype.card_subtype]
      rw [hnc, ← Nat.card_eq_fintype_card]
      exact hpt
    have hfiber_card : fiber.card ≤ k + 1 := by
      have hbi : fiber = (Finset.univ.filter fun p : P ↦ p ∈ l₀).sigma
          (fun p ↦ (Finset.univ : Finset (Fin (sz p)))) := by
        ext ⟨p, i⟩
        rw [Finset.mem_filter, Finset.mem_sigma]
        simp
      rw [hbi, Finset.card_sigma]
      simp_rw [Finset.card_fin]
      calc
        ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀), sz p
            = ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀),
                (m + if p = p₀ then 1 else 0) :=
              Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p = p₀ <;> simp [sz, hp]
        _ = (∑ _p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀), m) +
              ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀), (if p = p₀ then 1 else 0) :=
              Finset.sum_add_distrib
        _ ≤ (r - 1) * m + 1 := by
          rw [Finset.sum_const, smul_eq_mul, hline_card]
          have h1 : (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀),
              if p = p₀ then 1 else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> omega
          omega
        _ = k + 1 := by rw [hm]
    omega
  omega

/-- Affine-plane blowup lower bound for connected graphs on `2 * n + 2` vertices: if an affine
plane of order `r - 1` exists and `r - 1 ∣ 2 * n`, then `(r - 1) * (2 * n) + 2 ≤ R_r(G)`. -/
theorem example_path_i {r n : ℕ} {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1) (hdiv : r - 1 ∣ 2 * n)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = 2 * n + 2) :
    (r - 1) * (2 * n) + 2 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) :=
  affinePlane_blowup_ramsey_lower hord hdiv hG hW

/-- Specialization of the affine-plane blowup lower bound to `doubleStar n n`. -/
theorem example_path_i_doubleStar {r n : ℕ} {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1) (hdiv : r - 1 ∣ 2 * n) :
    (r - 1) * (2 * n) + 2 ≤ edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n n) :=
  example_path_i hord hdiv (isTree_doubleStar n n).1
    (isBalancedBipartite_doubleStar n).card_eq

end AffinePlaneBlowup

/-! ### 2. Example 1.2(ii): Disproof Without Connectedness and Repaired Bound -/

section BalancedBipartiteLower

/-- Refutation of the balanced-bipartite lower bound without connectedness: for `r = 3`, `n = 1`,
and the edgeless balanced bipartite graph `⊥` on `4` vertices, `R_3(⊥) ≤ 4 < 5`. -/
theorem example_path_ii_refuted :
    ∃ (r n : ℕ) (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      3 ≤ r ∧ IsBalancedBipartite G (n + 1) ∧
        ¬ ((r - 1) * (2 * n) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G)) := by
  refine ⟨3, 1, Fin 4, inferInstance, (⊥ : SimpleGraph (Fin 4)), le_rfl,
    isBalancedBipartite_bot 2, ?_⟩
  have hle : edgeRamseyNumber (fun _ : Fin 3 ↦ (⊥ : SimpleGraph (Fin 4))) ≤ 4 := by
    rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
    intro C
    refine ⟨0, ⟨⟨⟨id, fun {x y} h ↦ False.elim h⟩, Function.injective_id⟩⟩⟩
  omega

/-- Repaired balanced-bipartite lower bound: for every `r ≥ 3` and every connected balanced
bipartite graph `G` on `2 * (n + 1)` vertices, `(r - 1) * (2 * n) + 1 ≤ R_r(G)`. -/
theorem example_path_ii_repaired {r n : ℕ} (hr : 3 ≤ r) {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : IsBalancedBipartite G (n + 1)) (hconn : G.Connected) :
    (r - 1) * (2 * n) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let C0 : TopEdgeLabeling (Fin 0) (Fin r) :=
      EdgeLabeling.mk (fun u _ _ ↦ Fin.elim0 u) (fun u _ _ ↦ Fin.elim0 u)
    have hlt := lt_edgeRamseyNumber_of_topEdgeLabeling (V := Fin 0) (G := G) (N := 0)
      (Fintype.card_fin 0) C0 fun c ⟨f⟩ ↦ by
        have hle := Fintype.card_le_of_injective f f.injective
        rw [hG.card_eq, Fintype.card_fin] at hle
        omega
    omega
  set M : ℕ := r - 1
  have hM2 : 2 ≤ M := by omega
  have : NeZero (2 * M) := ⟨by omega⟩
  let V := ZMod (2 * M) × Fin n
  have hcardV : Fintype.card V = (r - 1) * (2 * n) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    dsimp only [M]
    ring
  let col : ZMod (2 * M) → ZMod (2 * M) → Fin r := fun a b ↦
    let d := (b - a).val
    if d = 0 ∨ d = M then ⟨M, by omega⟩
    else if d < M then ⟨a.val % M, Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
    else ⟨b.val % M, Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
  have hcol_symm : ∀ a b : ZMod (2 * M), col a b = col b a := by
    intro a b
    by_cases h0 : b - a = 0
    · have h0' : a - b = 0 := by rw [← neg_sub, h0, neg_zero]
      simp [col, h0, h0']
    · have h0' : a - b ≠ 0 := fun h ↦ h0 (by rw [← neg_sub, h, neg_zero])
      have hneg : a - b = -(b - a) := (neg_sub b a).symm
      have hval : (a - b).val = 2 * M - (b - a).val := by
        have : NeZero (b - a) := ⟨h0⟩
        rw [hneg]; exact ZMod.val_neg_of_ne_zero (b - a)
      have hpos : 0 < (b - a).val :=
        Nat.pos_of_ne_zero fun h ↦ h0 ((ZMod.val_eq_zero _).mp h)
      have hlt : (b - a).val < 2 * M := (b - a).val_lt
      by_cases hM : (b - a).val = M
      · have hM' : (a - b).val = M := by omega
        simp [col, hM, hM']
      · have hM' : (a - b).val ≠ M := by omega
        by_cases hltM : (b - a).val < M
        · have hgtM : ¬ ((a - b).val < M) := by omega
          simp [col, h0, h0', hM, hM', hltM, hgtM]
        · have hltM' : (a - b).val < M := by omega
          simp [col, h0, h0', hM, hM', hltM, hltM']
  let C : TopEdgeLabeling V (Fin r) :=
    EdgeLabeling.mk (fun u v _ ↦ col u.1 v.1) (fun u v _ ↦ hcol_symm v.1 u.1)
  have hlt := lt_edgeRamseyNumber_of_topEdgeLabeling (G := G) hcardV C fun c ⟨f⟩ ↦ by
    obtain ⟨s, t, hbi, hs, ht, hdisj, huniv⟩ := hG.exists_partition_univ
    obtain ⟨w₀, hw₀⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hval_cases : ∀ (a : ZMod (2 * M)) (k : ℕ), a.val % M = k →
        a = (k : ZMod (2 * M)) ∨ a = ((k + M : ℕ) : ZMod (2 * M)) := by
      intro a k hmod
      have hlt2M : a.val < 2 * M := a.val_lt
      by_cases hltM : a.val < M
      · left
        have heq : a.val = k := by rw [← hmod, Nat.mod_eq_of_lt hltM]
        rw [← ZMod.natCast_zmod_val a, heq]
      · right
        have hsub : (a.val - M) % M = k := by
          rw [← hmod, ← Nat.add_mod_right (a.val - M) M, Nat.sub_add_cancel (by omega)]
        have heq : a.val - M = k := by rw [← hsub, Nat.mod_eq_of_lt (by omega)]
        rw [← ZMod.natCast_zmod_val a]; congr 1; omega
    by_cases hcM : c.1 = M
    · have hmod_step : ∀ {u v : V}, (C.labelGraph c).Adj u v → u.1.val % M = v.1.val % M := by
        intro u v huv
        obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
        have hce' : col u.1 v.1 = c := by simpa [C, EdgeLabeling.get_mk] using hce
        have hval_eq : (col u.1 v.1).1 = M := by rw [hce', hcM]
        by_cases hd : (v.1 - u.1).val = 0 ∨ (v.1 - u.1).val = M
        · rcases hd with hd0 | hdM
          · have heq : v.1 = u.1 := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hd0)
            rw [heq]
          · have hsub : v.1 = u.1 + (M : ZMod (2 * M)) := by
              have h1 : v.1 - u.1 = (M : ZMod (2 * M)) := by
                rw [← ZMod.natCast_zmod_val (v.1 - u.1), hdM]
              exact eq_add_of_sub_eq' h1
            rw [hsub, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : M < 2 * M)]
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M 2), Nat.add_mod_right]
        · exfalso
          simp only [col, hd, ↓reduceIte] at hval_eq
          split_ifs at hval_eq
          · exact absurd hval_eq (ne_of_lt (Nat.mod_lt _ (by omega)))
          · exact absurd hval_eq (ne_of_lt (Nat.mod_lt _ (by omega)))
      have hmod_walk : ∀ {w₁ w₂ : W}, G.Walk w₁ w₂ →
          (f w₁).1.val % M = (f w₂).1.val % M := by
        intro w₁ w₂ p
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hmod_step (f.toHom.map_rel hadj)).trans ih
      let k₀ : ℕ := (f w₀).1.val % M
      let targets : Finset (ZMod (2 * M)) := {(k₀ : ZMod (2 * M)), ((k₀ + M : ℕ) : ZMod (2 * M))}
      have hmaps : ∀ w : W, f w ∈ targets ×ˢ (Finset.univ : Finset (Fin n)) := by
        intro w
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        have hmw : (f w).1.val % M = k₀ := (hmod_walk (hconn w₀ w).some).symm
        rcases hval_cases (f w).1 k₀ hmw with hv | hv <;> simp [targets, hv]
      have hcard_le : Fintype.card W ≤ (targets ×ˢ (Finset.univ : Finset (Fin n))).card := by
        calc
          Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ f.injective).symm
          _ ≤ (targets ×ˢ (Finset.univ : Finset (Fin n))).card :=
            Finset.card_le_card fun v hv ↦ by
              rcases Finset.mem_image.mp hv with ⟨w, -, rfl⟩
              exact hmaps w
      have hcard_rhs : (targets ×ˢ (Finset.univ : Finset (Fin n))).card ≤ 2 * n := by
        rw [Finset.card_product, Finset.card_fin]
        exact Nat.mul_le_mul_right n (Finset.card_le_two)
      rw [hG.card_eq] at hcard_le
      omega
    · have hc_lt : c.1 < M := by omega
      let a₀ : ZMod (2 * M) := (c.1 : ZMod (2 * M))
      let a₁ : ZMod (2 * M) := ((c.1 + M : ℕ) : ZMod (2 * M))
      let side : V → Bool := fun v ↦ decide ((v.1 - a₀).val < M)
      let hub : V → Bool := fun v ↦ decide (v.1.val % M = c.1)
      have hhub_cases : ∀ a : ZMod (2 * M), a.val % M = c.1 ↔ a = a₀ ∨ a = a₁ := by
        intro a
        constructor
        · intro hmod
          exact hval_cases a c.1 hmod
        · rintro (rfl | rfl)
          · dsimp only [a₀]
            rw [ZMod.val_natCast_of_lt (by omega : c.1 < 2 * M), Nat.mod_eq_of_lt hc_lt]
          · dsimp only [a₁]
            rw [ZMod.val_natCast_of_lt (by omega : c.1 + M < 2 * M), Nat.add_mod_right,
              Nat.mod_eq_of_lt hc_lt]
      have ha₁_sub : (a₁ - a₀).val = M := by
        have h1 : a₁ - a₀ = (M : ZMod (2 * M)) := by
          dsimp only [a₁, a₀]; push_cast; ring
        rw [h1, ZMod.val_natCast_of_lt (by omega : M < 2 * M)]
      have hedge_props : ∀ {u v : V}, (C.labelGraph c).Adj u v →
          side u = side v ∧ hub v = !(hub u) := by
        intro u v huv
        obtain ⟨_, hce⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
        have hce' : col u.1 v.1 = c := by simpa [C, EdgeLabeling.get_mk] using hce
        have hne0 : v.1 - u.1 ≠ 0 := by
          intro h0
          have hM : (col u.1 v.1).1 = M := by simp [col, h0]
          rw [hce'] at hM; omega
        have hneM : (v.1 - u.1).val ≠ M := by
          intro hM'
          have hM : (col u.1 v.1).1 = M := by simp [col, hM']
          rw [hce'] at hM; omega
        have hdir : ∀ {x y : ZMod (2 * M)}, 0 < (y - x).val → (y - x).val < M →
            x.val % M = c.1 →
            decide ((x - a₀).val < M) = decide ((y - a₀).val < M) ∧
            x.val % M = c.1 ∧ y.val % M ≠ c.1 := by
          intro x y hdpos hdlt hxmod
          have hy_eq : y - a₀ = (x - a₀) + (y - x) := by ring
          have hyne : y.val % M ≠ c.1 := by
            intro hymod
            have hx_eq : x = a₀ ∨ x = a₁ := (hhub_cases x).mp hxmod
            have hy_eq' : y = a₀ ∨ y = a₁ := (hhub_cases y).mp hymod
            rcases hx_eq with rfl | rfl <;> rcases hy_eq' with rfl | rfl
            · simp at hdpos
            · rw [ha₁_sub] at hdlt; omega
            · have : (a₀ - a₁).val = M := by
                have h2 : a₀ - a₁ = -(a₁ - a₀) := by ring
                have : NeZero (a₁ - a₀) := ⟨fun h ↦ by
                  have := congrArg ZMod.val h; rw [ha₁_sub, ZMod.val_zero] at this; omega⟩
                rw [h2, ZMod.val_neg_of_ne_zero (a₁ - a₀), ha₁_sub]
                omega
              omega
            · simp at hdpos
          rcases (hhub_cases x).mp hxmod with rfl | rfl
          · have hy0 : (y - a₀).val < M := hdlt
            have hMpos : 0 < M := by omega
            exact ⟨by simp [hy0, hMpos], hxmod, hyne⟩
          · have hy1 : (y - a₀).val = M + (y - a₁).val := by
              rw [hy_eq, ZMod.val_add, ha₁_sub, Nat.mod_eq_of_lt (by omega)]
            have hx1 : ¬ ((a₁ - a₀).val < M) := by rw [ha₁_sub]; omega
            have hy1' : ¬ ((y - a₀).val < M) := by rw [hy1]; omega
            exact ⟨by simp [hx1, hy1'], hxmod, hyne⟩
        by_cases hdlt : (v.1 - u.1).val < M
        · have humod : u.1.val % M = c.1 := by
            have := congrArg Fin.val hce'
            simpa [col, hne0, hneM, hdlt] using this
          have hdpos : 0 < (v.1 - u.1).val :=
            Nat.pos_of_ne_zero fun h ↦ hne0 ((ZMod.val_eq_zero _).mp h)
          obtain ⟨hs', hu', hv'⟩ := hdir hdpos hdlt humod
          exact ⟨hs', by simp [hub, hu', hv']⟩
        · have hvmod : v.1.val % M = c.1 := by
            have := congrArg Fin.val hce'
            simpa [col, hne0, hneM, hdlt] using this
          have hswap : (u.1 - v.1).val = 2 * M - (v.1 - u.1).val := by
            have : NeZero (v.1 - u.1) := ⟨hne0⟩
            rw [← neg_sub v.1 u.1]; exact ZMod.val_neg_of_ne_zero (v.1 - u.1)
          have hlt2M : (v.1 - u.1).val < 2 * M := (v.1 - u.1).val_lt
          have hdpos' : 0 < (u.1 - v.1).val := by omega
          have hdlt' : (u.1 - v.1).val < M := by omega
          obtain ⟨hs', hv', hu'⟩ := hdir hdpos' hdlt' hvmod
          exact ⟨hs'.symm, by simp [hub, hu', hv']⟩
      have hwalk : ∀ {w₁ w₂ : W}, G.Walk w₁ w₂ →
          side (f w₁) = side (f w₂) ∧
          ((w₁ ∈ s ↔ w₂ ∈ s) ↔ hub (f w₁) = hub (f w₂)) := by
        intro w₁ w₂ p
        induction p with
        | nil => exact ⟨rfl, by simp⟩
        | @cons u v w hadj _ ih =>
          obtain ⟨hs_uv, hhub_uv⟩ := hedge_props (f.toHom.map_rel hadj)
          have hmem_flip : (u ∈ s ↔ v ∉ s) := by
            rcases hbi.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hv_ns : v ∉ s := Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp hv)
              exact ⟨fun _ ↦ hv_ns, fun _ ↦ Finset.mem_coe.mp hu⟩
            · have hu_ns : u ∉ s := Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp hu)
              exact ⟨fun h ↦ False.elim (hu_ns h),
                fun h ↦ False.elim (h (Finset.mem_coe.mp hv))⟩
          refine ⟨hs_uv.trans ih.1, ?_⟩
          have ih2 := ih.2
          cases hb1 : hub (f u) <;> cases hb2 : hub (f w) <;> simp_all <;> tauto
      let bSide : Bool := side (f w₀)
      let targetA : ZMod (2 * M) := if bSide then a₀ else a₁
      have hhub_side_eq : ∀ v : V, hub v = true → side v = bSide → v.1 = targetA := by
        intro v hhv hsv
        have hmod : v.1.val % M = c.1 := of_decide_eq_true hhv
        rcases (hhub_cases v.1).mp hmod with h0 | h1
        · have hs0 : side v = true := by simp [side, h0]; omega
          have hb : bSide = true := hsv.symm.trans hs0
          simp [targetA, hb, h0]
        · have hs1 : side v = false := by simp [side, h1, ha₁_sub]
          have hb : bSide = false := hsv.symm.trans hs1
          simp [targetA, hb, h1]
      have hcard_box :
          (({targetA} : Finset (ZMod (2 * M))) ×ˢ (Finset.univ : Finset (Fin n))).card = n := by
        rw [Finset.card_product, Finset.card_singleton, Finset.card_fin, one_mul]
      by_cases hb0 : hub (f w₀) = true
      · have hmaps : ∀ w ∈ s,
            f w ∈ ({targetA} : Finset (ZMod (2 * M))) ×ˢ (Finset.univ : Finset (Fin n)) := by
          intro w hw
          obtain ⟨hs_w, hh_w⟩ := hwalk (hconn w₀ w).some
          have hhw : hub (f w) = true := (hh_w.mp ⟨fun _ ↦ hw, fun _ ↦ hw₀⟩).symm.trans hb0
          have hv1 : (f w).1 = targetA := hhub_side_eq (f w) hhw hs_w.symm
          rw [Finset.mem_product]
          exact ⟨Finset.mem_singleton.mpr hv1, Finset.mem_univ _⟩
        have hle : s.card ≤ n := by
          calc
            s.card = (s.image f).card := (Finset.card_image_of_injective _ f.injective).symm
            _ ≤ (({targetA} : Finset (ZMod (2 * M))) ×ˢ (Finset.univ : Finset (Fin n))).card :=
              Finset.card_le_card fun v hv ↦ by
                rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                exact hmaps w hw
            _ = n := hcard_box
        omega
      · have hb0' : hub (f w₀) = false := Bool.eq_false_iff.mpr hb0
        have hmaps : ∀ w ∈ t,
            f w ∈ ({targetA} : Finset (ZMod (2 * M))) ×ˢ (Finset.univ : Finset (Fin n)) := by
          intro w hw
          obtain ⟨hs_w, hh_w⟩ := hwalk (hconn w₀ w).some
          have hw_ns : w ∉ s := Finset.disjoint_right.mp hdisj hw
          have hne : hub (f w₀) ≠ hub (f w) := fun heq ↦ hw_ns ((hh_w.mpr heq).mp hw₀)
          have hhw : hub (f w) = true := by
            cases h : hub (f w)
            · exact absurd (hb0'.trans h.symm) hne
            · rfl
          have hv1 : (f w).1 = targetA := hhub_side_eq (f w) hhw hs_w.symm
          rw [Finset.mem_product]
          exact ⟨Finset.mem_singleton.mpr hv1, Finset.mem_univ _⟩
        have hle : t.card ≤ n := by
          calc
            t.card = (t.image f).card := (Finset.card_image_of_injective _ f.injective).symm
            _ ≤ (({targetA} : Finset (ZMod (2 * M))) ×ˢ (Finset.univ : Finset (Fin n))).card :=
              Finset.card_le_card fun v hv ↦ by
                rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                exact hmaps w hw
            _ = n := hcard_box
        omega
  exact Nat.succ_le_of_lt hlt

/-- Specialization of the balanced-bipartite lower bound to `doubleStar n n`. -/
theorem example_path_ii_doubleStar (r n : ℕ) (hr : 3 ≤ r) :
    (r - 1) * (2 * n) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n n) :=
  example_path_ii_repaired hr (isBalancedBipartite_doubleStar n)
    (isTree_doubleStar n n).1

end BalancedBipartiteLower

/-! ### 3. Average-Degree Subgraph Lemma, Observation 1.3, and Equation (1.2) -/

section AverageDegreeAndBounds

private lemma induce_degree_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = (G.neighborFinset x.1 ∩ S).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G x.1 y.1).mpr hy, y.2⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzN, hzS⟩
    exact ⟨⟨z, hzS⟩, (mem_neighborFinset _ x ⟨z, hzS⟩).mpr
      ((mem_neighborFinset G x.1 z).mp hzN), rfl⟩

private lemma twice_card_edges_induce_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeFinset.card =
      ∑ x ∈ S, (G.neighborFinset x ∩ S).card := by
  classical
  rw [← sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
  calc
    ∑ x : (S : Set V), (G.induce (S : Set V)).degree x
        = ∑ x : (S : Set V), (G.neighborFinset x.1 ∩ S).card :=
          Finset.sum_congr rfl fun x _ ↦ induce_degree_eq_card_inter G S x
    _ = ∑ x ∈ S, (G.neighborFinset x ∩ S).card := by
          simpa using Finset.sum_coe_sort S (fun x ↦ (G.neighborFinset x ∩ S).card)

/-- Every finite nonempty graph with average degree at least `d > 0` contains a nonempty induced
subgraph of average degree at least `d` and minimum degree strictly greater than `d / 2`. -/
theorem lem_avdeg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ} (hd : 0 < d)
    (havg : d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧
      d * (S.card : ℝ) ≤ 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) ∧
      ∀ (v : V) (hv : v ∈ S), d / 2 < ((G.induce (S : Set V)).degree ⟨v, hv⟩ : ℝ) := by
  classical
  have hmain : ∀ k : ℕ, ∀ S : Finset V, S.card = k → S.Nonempty →
      d * (S.card : ℝ) ≤ ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) →
      ∃ T : Finset V, T.Nonempty ∧
        d * (T.card : ℝ) ≤ ∑ x ∈ T, ((G.neighborFinset x ∩ T).card : ℝ) ∧
        ∀ x ∈ T, d / 2 < ((G.neighborFinset x ∩ T).card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard hne hsum
      by_cases hall : ∀ x ∈ S, d / 2 < ((G.neighborFinset x ∩ S).card : ℝ)
      · exact ⟨S, hne, hsum, hall⟩
      · push Not at hall
        obtain ⟨x₀, hx₀S, hx₀deg⟩ := hall
        have hS2 : 2 ≤ S.card := by
          by_contra hlt2
          have h1 : S.card = 1 := by
            have := Finset.card_pos.mpr hne; omega
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
          have hy0 : (G.neighborFinset y ∩ {y}).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hN, hmem⟩
            rw [Finset.mem_singleton.mp hmem] at hN
            exact G.loopless.irrefl y ((mem_neighborFinset G y y).mp hN)
          rw [Finset.sum_singleton, hy0, Finset.card_singleton] at hsum
          simp only [Nat.cast_one, mul_one, Nat.cast_zero] at hsum
          linarith
        let T : Finset V := S.erase x₀
        have hTcard : T.card = S.card - 1 := Finset.card_erase_of_mem hx₀S
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hsum_drop :
            (∑ y ∈ S, (G.neighborFinset y ∩ S).card) =
              (∑ y ∈ T, (G.neighborFinset y ∩ T).card) +
                2 * (G.neighborFinset x₀ ∩ S).card := by
          have hsplit : ∑ y ∈ S, (G.neighborFinset y ∩ S).card =
              (G.neighborFinset x₀ ∩ S).card + ∑ y ∈ T, (G.neighborFinset y ∩ S).card := by
            rw [← Finset.add_sum_erase S _ hx₀S]
          have hterm : ∀ y ∈ T, (G.neighborFinset y ∩ S).card =
              (G.neighborFinset y ∩ T).card + (if G.Adj y x₀ then 1 else 0) := by
            intro y _
            have hdecomp : G.neighborFinset y ∩ S =
                if G.Adj y x₀ then insert x₀ (G.neighborFinset y ∩ T)
                else G.neighborFinset y ∩ T := by
              ext z
              by_cases hadj : G.Adj y x₀ <;> by_cases hz : z = x₀ <;>
                simp [T, hadj, hz, mem_neighborFinset, hx₀S]
            rw [hdecomp]
            split_ifs with hadj
            · rw [Finset.card_insert_of_notMem (by simp [T])]
            · simp
          have hcross : (∑ y ∈ T, if G.Adj y x₀ then 1 else 0) =
              (G.neighborFinset x₀ ∩ S).card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_one]
            congr 1
            ext y
            simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, T, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hyS⟩, hadj⟩
              exact ⟨hadj.symm, hyS⟩
            · rintro ⟨hadj, hyS⟩
              exact ⟨⟨(G.ne_of_adj hadj).symm, hyS⟩, hadj.symm⟩
          rw [hsplit, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hcross]
          omega
        have hsumT : d * (T.card : ℝ) ≤ ∑ x ∈ T, ((G.neighborFinset x ∩ T).card : ℝ) := by
          have hdropR : (∑ y ∈ S, ((G.neighborFinset y ∩ S).card : ℝ)) =
              (∑ y ∈ T, ((G.neighborFinset y ∩ T).card : ℝ)) +
                2 * ((G.neighborFinset x₀ ∩ S).card : ℝ) := by
            exact_mod_cast hsum_drop
          have hTcast : (T.card : ℝ) = (S.card : ℝ) - 1 := by
            rw [hTcard, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hTcast]
          linarith
        exact ih T.card (by omega) T rfl hTne hsumT
  have huniv_sum : d * ((Finset.univ : Finset V).card : ℝ) ≤
      ∑ x ∈ (Finset.univ : Finset V), ((G.neighborFinset x ∩ Finset.univ).card : ℝ) := by
    have hEq : (∑ x ∈ (Finset.univ : Finset V), (G.neighborFinset x ∩ Finset.univ).card) =
        2 * G.edgeFinset.card := by
      simp_rw [Finset.inter_univ, card_neighborFinset_eq_degree]
      exact sum_degrees_eq_twice_card_edges G
    have hEqR : (∑ x ∈ (Finset.univ : Finset V), ((G.neighborFinset x ∩ Finset.univ).card : ℝ)) =
        2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hEq
    rw [Finset.card_univ, hEqR]
    exact havg
  obtain ⟨S, hSne, hSsum, hSmin⟩ := hmain (Finset.univ : Finset V).card Finset.univ rfl
    Finset.univ_nonempty huniv_sum
  refine ⟨S, hSne, ?_, fun v hv ↦ ?_⟩
  · have hEqR : 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) =
        ∑ x ∈ S, ((G.neighborFinset x ∩ S).card : ℝ) := by
      exact_mod_cast twice_card_edges_induce_eq_sum G S
    rw [hEqR]
    exact hSsum
  · rw [induce_degree_eq_card_inter G S ⟨v, hv⟩]
    exact hSmin v hv

/-- Erdős–Sós special case for balanced double stars: if `G` has `r * (2 * n) + 2` vertices and at
least `choose (|V|) 2 / r` edges (`r ≥ 1`), then `doubleStar n n ⊑ G`. -/
theorem obs_ES {r n : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = r * (2 * n) + 2)
    (hE : ((Nat.choose (Fintype.card V) 2 : ℝ) / (r : ℝ)) ≤ (G.edgeFinset.card : ℝ)) :
    doubleStar n n ⊑ G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let d : ℝ := 2 * (n : ℝ) + 1 / (r : ℝ)
  have hd : 0 < d := by positivity
  have havg : d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have hchoose : 2 * Nat.choose (Fintype.card V) 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right, mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    have hchooseR : 2 * (Nat.choose (Fintype.card V) 2 : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have h1 : 1 ≤ Fintype.card V := by omega
      have hcast : ((2 * Nat.choose (Fintype.card V) 2 : ℕ) : ℝ) =
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hchoose
      push_cast [Nat.cast_sub h1] at hcast
      exact hcast
    have hVcast : (Fintype.card V : ℝ) - 1 = (r : ℝ) * (2 * (n : ℝ)) + 1 := by
      have h1 : Fintype.card V - 1 = r * (2 * n) + 1 := by omega
      have h2 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← h2, h1]; push_cast; ring
    have hd_eq : d * (Fintype.card V : ℝ) =
        2 * ((Nat.choose (Fintype.card V) 2 : ℝ) / (r : ℝ)) := by
      rw [mul_div_assoc', hchooseR, hVcast]
      dsimp only [d]
      field_simp [hrpos.ne']
    linarith
  obtain ⟨S, hSne, hSavg, hSmin⟩ := lem_avdeg G hd havg
  let H := G.induce (S : Set V)
  have hsumH : d * (S.card : ℝ) ≤ ∑ x : (S : Set V), (H.degree x : ℝ) := by
    have hEq : (∑ x : (S : Set V), (H.degree x : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast sum_degrees_eq_twice_card_edges H
    rw [hEq]
    exact hSavg
  have hneS : (Finset.univ : Finset (S : Set V)).Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
  have hcardS : Fintype.card (S : Set V) = S.card := by simp
  obtain ⟨u, -, hu_deg⟩ := Finset.exists_le_of_sum_le hneS (show
      ∑ _x ∈ (Finset.univ : Finset (S : Set V)), d ≤
        ∑ x ∈ (Finset.univ : Finset (S : Set V)), (H.degree x : ℝ) by
    rw [Finset.sum_const, Finset.card_univ, hcardS, nsmul_eq_mul, mul_comm]
    exact hsumH)
  have hdu : 2 * n + 1 ≤ H.degree u := by
    have hlt : (2 * n : ℝ) < (H.degree u : ℝ) := by
      have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      linarith [show d = 2 * (n : ℝ) + 1 / (r : ℝ) from rfl]
    have hltN : 2 * n < H.degree u := by exact_mod_cast hlt
    omega
  have hu_pos : 0 < (H.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hu_pos
  have huv : H.Adj u v := (mem_neighborFinset H u v).mp hv
  have hdv : n + 1 ≤ H.degree v := by
    have hmin_v := hSmin v.1 v.2
    have hlt : (n : ℝ) < (H.degree v : ℝ) := by
      have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      linarith [show d = 2 * (n : ℝ) + 1 / (r : ℝ) from rfl]
    have hltN : n < H.degree v := by exact_mod_cast hlt
    omega
  have hunion : 2 * n + 2 ≤ (H.neighborFinset u ∪ H.neighborFinset v).card := by
    have hsub : insert u (H.neighborFinset u) ⊆ H.neighborFinset u ∪ H.neighborFinset v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · rw [hxu]
        exact Finset.mem_union_right _ ((mem_neighborFinset H v u).mpr huv.symm)
      · exact Finset.mem_union_left _ hx'
    have hnotmem : u ∉ H.neighborFinset u :=
      fun h ↦ H.loopless.irrefl u ((mem_neighborFinset H u u).mp h)
    calc
      2 * n + 2 ≤ H.degree u + 1 := by omega
      _ = (insert u (H.neighborFinset u)).card := by
        rw [Finset.card_insert_of_notMem hnotmem, card_neighborFinset_eq_degree]
      _ ≤ (H.neighborFinset u ∪ H.neighborFinset v).card := Finset.card_le_card hsub
  have hsubH : doubleStar n n ⊑ H :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
      ⟨u, v, huv, by omega, hdv, by omega⟩
  have hHG : H ⊑ G := ⟨⟨⟨Subtype.val, fun {_ _} h ↦ h⟩, Subtype.val_injective⟩⟩
  exact hsubH.trans hHG

/-- Baseline lower and upper bounds `(r - 1) * (2 * n) + 1 ≤ R_r(S_{n,n}) ≤ r * (2 * n) + 2` for
all `r ≥ 3`. -/
theorem eq_bounds {r n : ℕ} (hr : 3 ≤ r) :
    (r - 1) * (2 * n) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ∧
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ≤ r * (2 * n) + 2 := by
  classical
  refine ⟨example_path_ii_doubleStar r n hr, ?_⟩
  set N : ℕ := r * (2 * n) + 2
  rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
  intro C
  have hsum_edges : ∑ c : Fin r, (C.labelGraph c).edgeFinset.card = Nat.choose N 2 := by
    have h2 : 2 * ∑ c : Fin r, (C.labelGraph c).edgeFinset.card = 2 * Nat.choose N 2 := by
      calc
        2 * ∑ c : Fin r, (C.labelGraph c).edgeFinset.card
            = ∑ c : Fin r, 2 * (C.labelGraph c).edgeFinset.card := Finset.mul_sum _ _ _
        _ = ∑ c : Fin r, ∑ v : Fin N, (C.labelGraph c).degree v :=
            Finset.sum_congr rfl fun c _ ↦ (sum_degrees_eq_twice_card_edges _).symm
        _ = ∑ v : Fin N, ∑ c : Fin r, (C.labelGraph c).degree v := Finset.sum_comm
        _ = ∑ _v : Fin N, (N - 1) :=
            Finset.sum_congr rfl fun v _ ↦ by
              rw [topEdgeLabeling_sum_degree, Fintype.card_fin]
        _ = N * (N - 1) := by simp [Finset.sum_const]
        _ = 2 * Nat.choose N 2 := by
            rw [Nat.choose_two_right, mul_comm 2,
              Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    omega
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hhr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le hne (show
      ∑ _c ∈ (Finset.univ : Finset (Fin r)), ((Nat.choose N 2 : ℝ) / (r : ℝ)) ≤
        ∑ c ∈ (Finset.univ : Finset (Fin r)), ((C.labelGraph c).edgeFinset.card : ℝ) by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hhr.ne']
    exact_mod_cast hsum_edges.ge)
  refine ⟨c, obs_ES (by omega : 1 ≤ r) (C.labelGraph c) (Fintype.card_fin N) ?_⟩
  simpa [Fintype.card_fin] using hc

end AverageDegreeAndBounds

/-! ### 4. Section 2: Degree-Partition Analysis, Cauchy–Schwarz Bound, and Theorem 1.5 -/

section MainTheorem

/-- If `L(G)` is nonempty, then either `G` contains every double star on `2 * n + 2` vertices, or
all edges incident to `L(G)` go to `S(G)` (and `S(G)` is nonempty). Note that
`2 * n + 2 ≤ Fintype.card V` follows automatically from `(largeDegSet G n).Nonempty`. -/
theorem obs_SL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hL : (largeDegSet G n).Nonempty) :
    (∀ p : {p : ℕ × ℕ // p.1 + p.2 + 2 = 2 * n + 2}, doubleStar p.1.1 p.1.2 ⊑ G) ∨
      ((∑ v ∈ largeDegSet G n, G.degree v =
          crossEdgeCount G (largeDegSet G n) (smallDegSet G n)) ∧
        (smallDegSet G n).Nonempty) := by
  by_cases hcross : ∃ u ∈ largeDegSet G n, ∃ v ∈ G.neighborFinset u, v ∉ smallDegSet G n
  · left
    obtain ⟨u, huL, v, hvN, hvNS⟩ := hcross
    have huv : G.Adj u v := (mem_neighborFinset G u v).mp hvN
    have hdu : 2 * n + 1 ≤ G.degree u := (mem_largeDegSet G n).mp huL
    have hdv : n + 1 ≤ G.degree v := by
      have := (mem_smallDegSet G n).not.mp hvNS
      omega
    have hunion : 2 * n + 2 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
      have hsub : insert u (G.neighborFinset u) ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxu | hx'
        · rw [hxu]
          exact Finset.mem_union_right _ ((mem_neighborFinset G v u).mpr huv.symm)
        · exact Finset.mem_union_left _ hx'
      have hnotmem : u ∉ G.neighborFinset u :=
        fun h ↦ G.loopless.irrefl u ((mem_neighborFinset G u u).mp h)
      calc
        2 * n + 2 ≤ G.degree u + 1 := by omega
        _ = (insert u (G.neighborFinset u)).card := by
          rw [Finset.card_insert_of_notMem hnotmem, card_neighborFinset_eq_degree]
        _ ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := Finset.card_le_card hsub
    rintro ⟨⟨n₁, n₂⟩, hsum⟩
    dsimp only at hsum ⊢
    by_cases hle : n₂ ≤ n
    · exact doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
        ⟨u, v, huv, by omega, by omega, by omega⟩
    · exact doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
        ⟨v, u, huv.symm, by omega, by omega, by rw [Finset.union_comm]; omega⟩
  · right
    push Not at hcross
    refine ⟨?_, ?_⟩
    · rw [crossEdgeCount_def]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hinter : G.neighborFinset u ∩ smallDegSet G n = G.neighborFinset u :=
        Finset.inter_eq_left.mpr fun v hv ↦ hcross u hu v hv
      rw [hinter, card_neighborFinset_eq_degree]
    · obtain ⟨u, huL⟩ := hL
      have hdu : 2 * n + 1 ≤ G.degree u := (mem_largeDegSet G n).mp huL
      have hpos : 0 < (G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, hcross u huL v hv⟩

/-- For `r ≥ 2` and `N ≥ (2 * r - 1) * n + 2`, every `r`-coloring of `K_N` either contains a
monochromatic copy of every double star on `2 * n + 2` vertices, or has every monochromatic degree
between `n + 1` and `2 * n`. -/
theorem lemma_emptyLall {r n N : ℕ} (hr : 2 ≤ r) (hN : (2 * r - 1) * n + 2 ≤ N)
    (C : TopEdgeLabeling (Fin N) (Fin r)) :
    (∃ c : Fin r, ∀ p : {p : ℕ × ℕ // p.1 + p.2 + 2 = 2 * n + 2},
        doubleStar p.1.1 p.1.2 ⊑ C.labelGraph c) ∨
      (∀ (c : Fin r) (v : Fin N),
        n + 1 ≤ (C.labelGraph c).degree v ∧ (C.labelGraph c).degree v ≤ 2 * n) := by
  classical
  by_cases hds : ∃ c : Fin r, ∀ p : {p : ℕ × ℕ // p.1 + p.2 + 2 = 2 * n + 2},
      doubleStar p.1.1 p.1.2 ⊑ C.labelGraph c
  · exact Or.inl hds
  right
  let L : Fin r → Finset (Fin N) := fun c ↦ largeDegSet (C.labelGraph c) n
  let M : Fin r → Finset (Fin N) := fun c ↦ medDegSet (C.labelGraph c) n
  let S : Fin r → Finset (Fin N) := fun c ↦ smallDegSet (C.labelGraph c) n
  have hSL : ∀ v : Fin N, ∀ c₀ : Fin r, v ∈ S c₀ → ∃ c₁ : Fin r, v ∈ L c₁ := by
    intro v c₀ hvS
    have hdeg0 : (C.labelGraph c₀).degree v ≤ n := (mem_smallDegSet _ n).mp hvS
    have htot : ∑ c : Fin r, (C.labelGraph c).degree v = N - 1 := by
      rw [topEdgeLabeling_sum_degree, Fintype.card_fin]
    have hrest : (r - 1) * (2 * n) + 1 ≤
        ∑ c ∈ Finset.univ.erase c₀, (C.labelGraph c).degree v := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun c ↦ (C.labelGraph c).degree v)
        (Finset.mem_univ c₀)
      have hmul : (r - 1) * (2 * n) + n = (2 * r - 1) * n := by
        zify [show 1 ≤ r by omega, show 1 ≤ 2 * r by omega]; ring
      omega
    have hcard_er : (Finset.univ.erase c₀ : Finset (Fin r)).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
    by_contra hnone
    push Not at hnone
    have hle : ∑ c ∈ Finset.univ.erase c₀, (C.labelGraph c).degree v ≤ (r - 1) * (2 * n) := by
      calc
        ∑ c ∈ Finset.univ.erase c₀, (C.labelGraph c).degree v
            ≤ ∑ _c ∈ Finset.univ.erase c₀, (2 * n) :=
              Finset.sum_le_sum fun c _ ↦ by
                have := (mem_largeDegSet (C.labelGraph c) n).not.mp (hnone c)
                omega
        _ = (r - 1) * (2 * n) := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
    omega
  let Lall : Finset (Fin N) := Finset.univ.filter fun v ↦ ∃ c : Fin r, v ∈ L c
  have hLall_empty : Lall = ∅ := by
    by_contra hne
    have hLne : Lall.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hLiSi : ∀ c : Fin r, ∑ v ∈ L c, (C.labelGraph c).degree v ≤ (S c).card * n := by
      intro c
      by_cases hLc : (L c).Nonempty
      · rcases obs_SL (C.labelGraph c) hLc with hall | ⟨heq, _⟩
        · exact False.elim (hds ⟨c, hall⟩)
        · calc
            ∑ v ∈ L c, (C.labelGraph c).degree v
                = crossEdgeCount (C.labelGraph c) (L c) (S c) := heq
            _ ≤ ∑ v ∈ S c, (C.labelGraph c).degree v :=
                crossEdgeCount_le_sum_degree_right _ _ _
            _ ≤ ∑ _v ∈ S c, n :=
                Finset.sum_le_sum fun v hv ↦ (mem_smallDegSet _ n).mp hv
            _ = (S c).card * n := by rw [Finset.sum_const, smul_eq_mul]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hLc, Finset.sum_empty]
        exact Nat.zero_le _
    let lam : Fin N → Finset (Fin r) := fun v ↦ Finset.univ.filter fun c ↦ v ∈ L c
    let sig : Fin N → Finset (Fin r) := fun v ↦ Finset.univ.filter fun c ↦ v ∈ S c
    let med : Fin N → Finset (Fin r) := fun v ↦ Finset.univ.filter fun c ↦ v ∈ M c
    have hpart_v : ∀ v : Fin N, (lam v).card + (sig v).card + (med v).card = r ∧
        (∑ c ∈ lam v, (C.labelGraph c).degree v) + (∑ c ∈ sig v, (C.labelGraph c).degree v) +
          (∑ c ∈ med v, (C.labelGraph c).degree v) = N - 1 := by
      intro v
      have hdisjLS : Disjoint (lam v) (sig v) := Finset.disjoint_left.mpr fun c hcL hcS ↦
        Finset.disjoint_left.mp (disjoint_largeDegSet_smallDegSet (C.labelGraph c) n)
          (Finset.mem_filter.mp hcL).2 (Finset.mem_filter.mp hcS).2
      have hdisjLM : Disjoint (lam v) (med v) := Finset.disjoint_left.mpr fun c hcL hcM ↦
        Finset.disjoint_left.mp (disjoint_largeDegSet_medDegSet (C.labelGraph c) n)
          (Finset.mem_filter.mp hcL).2 (Finset.mem_filter.mp hcM).2
      have hdisjSM : Disjoint (sig v) (med v) := Finset.disjoint_left.mpr fun c hcS hcM ↦
        Finset.disjoint_left.mp (disjoint_medDegSet_smallDegSet (C.labelGraph c) n)
          (Finset.mem_filter.mp hcM).2 (Finset.mem_filter.mp hcS).2
      have hunion : (lam v ∪ sig v) ∪ med v = Finset.univ := by
        ext c
        simp only [lam, sig, med, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true, L, M, S, mem_largeDegSet, mem_medDegSet, mem_smallDegSet]
        omega
      have hdisjLSM : Disjoint (lam v ∪ sig v) (med v) :=
        Finset.disjoint_union_left.mpr ⟨hdisjLM, hdisjSM⟩
      constructor
      · have hc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisjLSM, Finset.card_union_of_disjoint hdisjLS,
          Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      · have hs := Finset.sum_union hdisjLSM (f := fun c ↦ (C.labelGraph c).degree v)
        rw [hunion, Finset.sum_union hdisjLS] at hs
        rw [← hs, topEdgeLabeling_sum_degree, Fintype.card_fin]
    have hv_bound : ∀ v ∈ Lall, (sig v).card * n + 1 ≤
        ∑ c ∈ lam v, (C.labelGraph c).degree v := by
      intro v hv
      obtain ⟨hcard_v, hsum_v⟩ := hpart_v v
      have hlam_pos : 1 ≤ (lam v).card := by
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      have hsig_le : ∑ c ∈ sig v, (C.labelGraph c).degree v ≤ (sig v).card * n := by
        calc
          ∑ c ∈ sig v, (C.labelGraph c).degree v ≤ ∑ _c ∈ sig v, n :=
            Finset.sum_le_sum fun c hc ↦ (mem_smallDegSet _ n).mp (Finset.mem_filter.mp hc).2
          _ = (sig v).card * n := by rw [Finset.sum_const, smul_eq_mul]
      have hmed_le : ∑ c ∈ med v, (C.labelGraph c).degree v ≤ (med v).card * (2 * n) := by
        calc
          ∑ c ∈ med v, (C.labelGraph c).degree v ≤ ∑ _c ∈ med v, (2 * n) :=
            Finset.sum_le_sum fun c hc ↦ ((mem_medDegSet _ n).mp (Finset.mem_filter.mp hc).2).2
          _ = (med v).card * (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
      have h2r : (2 * r - 1) * n + 1 ≤ N - 1 := by omega
      have halg : (sig v).card * n + 1 + (sig v).card * n + (med v).card * (2 * n) ≤
          (2 * r - 1) * n + 1 := by
        zify [show 1 ≤ 2 * r by omega]
        have hcZ : ((lam v).card : ℤ) + ((sig v).card : ℤ) + ((med v).card : ℤ) = (r : ℤ) := by
          exact_mod_cast hcard_v
        have hlamZ : (1 : ℤ) ≤ ((lam v).card : ℤ) := by exact_mod_cast hlam_pos
        nlinarith
      omega
    have hdouble_L : ∑ c : Fin r, ∑ v ∈ L c, (C.labelGraph c).degree v =
        ∑ v ∈ Lall, ∑ c ∈ lam v, (C.labelGraph c).degree v := by
      have h1 : ∀ c : Fin r, ∑ v ∈ L c, (C.labelGraph c).degree v =
          ∑ v : Fin N, if v ∈ L c then (C.labelGraph c).degree v else 0 := fun c ↦ by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ v ∈ Lall, ∑ c ∈ lam v, (C.labelGraph c).degree v =
          ∑ v : Fin N, ∑ c : Fin r, if v ∈ L c then (C.labelGraph c).degree v else 0 := by
        have hstep : ∀ v : Fin N, ∑ c ∈ lam v, (C.labelGraph c).degree v =
            ∑ c : Fin r, if v ∈ L c then (C.labelGraph c).degree v else 0 := fun v ↦ by
          simp [lam, Finset.sum_filter]
        rw [Finset.sum_congr rfl fun v _ ↦ hstep v]
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun hvc ↦ False.elim (hv ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hvc⟩⟩
      rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_comm, ← h2]
    have hdouble_S : ∑ c : Fin r, (S c).card = ∑ v ∈ Lall, (sig v).card := by
      have h1 : ∀ c : Fin r, (S c).card = ∑ v : Fin N, if v ∈ S c then 1 else 0 := fun c ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : ∑ v ∈ Lall, (sig v).card =
          ∑ v : Fin N, ∑ c : Fin r, if v ∈ S c then 1 else 0 := by
        have hstep : ∀ v : Fin N, (sig v).card = ∑ c : Fin r, if v ∈ S c then 1 else 0 :=
          fun v ↦ by dsimp only [sig]; rw [Finset.card_filter]
        rw [Finset.sum_congr rfl fun v _ ↦ hstep v]
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun hvc ↦ False.elim (hv ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSL v c hvc⟩
      rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_comm, ← h2]
    have hlt : ∑ v ∈ Lall, (sig v).card * n < ∑ v ∈ Lall, ∑ c ∈ lam v, (C.labelGraph c).degree v :=
      Finset.sum_lt_sum_of_nonempty hLne fun v hv ↦ Nat.lt_of_succ_le (hv_bound v hv)
    have hle : ∑ v ∈ Lall, ∑ c ∈ lam v, (C.labelGraph c).degree v ≤
        ∑ v ∈ Lall, (sig v).card * n := by
      calc
        ∑ v ∈ Lall, ∑ c ∈ lam v, (C.labelGraph c).degree v
            = ∑ c : Fin r, ∑ v ∈ L c, (C.labelGraph c).degree v := hdouble_L.symm
        _ ≤ ∑ c : Fin r, (S c).card * n := Finset.sum_le_sum fun c _ ↦ hLiSi c
        _ = (∑ c : Fin r, (S c).card) * n := (Finset.sum_mul _ _ _).symm
        _ = (∑ v ∈ Lall, (sig v).card) * n := by rw [hdouble_S]
        _ = ∑ v ∈ Lall, (sig v).card * n := Finset.sum_mul _ _ _
    omega
  intro c v
  have hnotL : v ∉ L c := fun hvL ↦ by
    have : v ∈ Lall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hvL⟩⟩
    rw [hLall_empty] at this
    exact Finset.notMem_empty v this
  have hnotS : v ∉ S c := fun hvS ↦ by
    obtain ⟨c₁, hc₁⟩ := hSL v c hvS
    have : v ∈ Lall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c₁, hc₁⟩⟩
    rw [hLall_empty] at this
    exact Finset.notMem_empty v this
  have hle2n : (C.labelGraph c).degree v ≤ 2 * n := by
    have := (mem_largeDegSet (C.labelGraph c) n).not.mp hnotL; omega
  have hgen1 : n + 1 ≤ (C.labelGraph c).degree v := by
    have := (mem_smallDegSet (C.labelGraph c) n).not.mp hnotS; omega
  exact ⟨hgen1, hle2n⟩

/-- Elementary Cauchy–Schwarz upper bound for the family of all double stars of order `k`:
if `2 ≤ r`, `2 ≤ k ≤ N`, and `(r - 1) ^ 2 * (k - 1) < r * (N - k + 1)`, then
`R_r(\mathcal{S}_k) ≤ N`. -/
theorem cauchy_schwarz_doubleStar {r k N : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hkN : k ≤ N)
    (hcs : (r - 1) ^ 2 * (k - 1) < r * (N - k + 1)) :
    doubleStarFamilyEdgeRamseyNumber r k ≤ N := by
  classical
  rw [doubleStarFamilyEdgeRamseyNumber_le_iff hk, isGraphFamilyEdgeRamsey_iff]
  intro C
  by_contra hfree
  push Not at hfree
  have hbound : ∀ (c : Fin r) (u v : Fin N), (C.labelGraph c).Adj u v →
      ((C.labelGraph c).neighborFinset u ∪ (C.labelGraph c).neighborFinset v).card ≤ k - 1 := by
    intro c u v huv
    by_contra hgt
    have hk_le : k ≤ ((C.labelGraph c).neighborFinset u ∪ (C.labelGraph c).neighborFinset v).card :=
      by omega
    obtain ⟨p, hp⟩ := (exists_doubleStar_isContained_iff hk).mpr ⟨u, v, huv, hk_le⟩
    exact (hfree c p).elim hp.some
  have hNpos : 0 < N := by omega
  let x : Fin N := ⟨0, hNpos⟩
  have hsum_x : ∑ c : Fin r, (C.labelGraph c).degree x = N - 1 := by
    rw [topEdgeLabeling_sum_degree, Fintype.card_fin]
  have hrne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hex_c₀ : ∃ c₀ : Fin r, N - 1 ≤ r * (C.labelGraph c₀).degree x := by
    by_contra hall
    push Not at hall
    have hlt : r * (N - 1) < r * (N - 1) := by
      calc
        r * (N - 1) = r * ∑ c : Fin r, (C.labelGraph c).degree x := by rw [hsum_x]
        _ = ∑ c : Fin r, r * (C.labelGraph c).degree x := Finset.mul_sum _ _ _
        _ < ∑ _c : Fin r, (N - 1) := Finset.sum_lt_sum_of_nonempty hrne fun c _ ↦ hall c
        _ = r * (N - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact lt_irrefl _ hlt
  obtain ⟨c₀, hc₀⟩ := hex_c₀
  let A : Finset (Fin N) := (C.labelGraph c₀).neighborFinset x
  let B : Finset (Fin N) := (Finset.univ.erase x) \ A
  set a : ℕ := A.card
  set b : ℕ := B.card
  have ha_eq : a = (C.labelGraph c₀).degree x := card_neighborFinset_eq_degree _ _
  have hx_not_A : x ∉ A :=
    fun h ↦ (C.labelGraph c₀).loopless.irrefl x ((mem_neighborFinset _ x x).mp h)
  have hA_sub : A ⊆ Finset.univ.erase x := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hx_not_A (h ▸ hy), Finset.mem_univ _⟩
  have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
  have hab : a + b = N - 1 := by
    have hcardB : b = (Finset.univ.erase x).card - a := Finset.card_sdiff_of_subset hA_sub
    have her : (Finset.univ.erase x).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have ha_le : a ≤ N - 1 := by
      have := Finset.card_le_card hA_sub; omega
    omega
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha_eq] at ha0
    rw [ha0, mul_zero] at hc₀
    omega
  have hdeg_B_c₀ : ∀ y ∈ A, ((C.labelGraph c₀).neighborFinset y ∩ B).card + (a + 1) ≤ k - 1 := by
    intro y hy
    have hxy : (C.labelGraph c₀).Adj x y := (mem_neighborFinset _ x y).mp hy
    have hsub : insert x A ∪ ((C.labelGraph c₀).neighborFinset y ∩ B) ⊆
        (C.labelGraph c₀).neighborFinset x ∪ (C.labelGraph c₀).neighborFinset y := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hzA
        · exact Finset.mem_union_right _ ((mem_neighborFinset _ y x).mpr hxy.symm)
        · exact Finset.mem_union_left _ hzA
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp hz2).1
    have hdisj : Disjoint (insert x A) ((C.labelGraph c₀).neighborFinset y ∩ B) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzB : z ∈ B := (Finset.mem_inter.mp hz2).2
      rcases Finset.mem_insert.mp hz1 with rfl | hzA
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzB).1).1 rfl
      · exact (Finset.mem_sdiff.mp hzB).2 hzA
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx_not_A] at hcard
    have hle := hbound c₀ x y hxy
    omega
  have hb_pos : 1 ≤ b := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp ha_pos
    have := hdeg_B_c₀ y hy
    omega
  have hcross_all : ∀ y ∈ A,
      ∑ c : Fin r, ((C.labelGraph c).neighborFinset y ∩ B).card = b := by
    intro y hy
    have hpart : (Finset.univ.biUnion fun c : Fin r ↦ (C.labelGraph c).neighborFinset y ∩ B) =
        B := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        mem_neighborFinset, TopEdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨_, -, hwB⟩; exact hwB
      · intro hwB
        have hne : y ≠ w := fun h ↦ Finset.disjoint_left.mp hdisjAB hy (h ▸ hwB)
        exact ⟨C.get y w hne, ⟨hne, rfl⟩, hwB⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)))
        (fun c ↦ (C.labelGraph c).neighborFinset y ∩ B) := fun c₁ _ c₂ _ hne ↦
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        obtain ⟨_, hc1⟩ := (TopEdgeLabeling.labelGraph_adj y w).mp
          ((mem_neighborFinset _ y w).mp (Finset.mem_inter.mp hw1).1)
        obtain ⟨_, hc2⟩ := (TopEdgeLabeling.labelGraph_adj y w).mp
          ((mem_neighborFinset _ y w).mp (Finset.mem_inter.mp hw2).1)
        exact hne (hc1.symm.trans hc2)
    have hc := congrArg Finset.card hpart
    rw [Finset.card_biUnion hdisj] at hc
    exact hc
  have hsum_non_c₀ : a * (N - k + 1) ≤
      ∑ c ∈ Finset.univ.erase c₀, crossEdgeCount (C.labelGraph c) A B := by
    have hy_non : ∀ y ∈ A,
        N - k + 1 ≤ ∑ c ∈ Finset.univ.erase c₀, ((C.labelGraph c).neighborFinset y ∩ B).card := by
      intro y hy
      have htot := hcross_all y hy
      have hsp := Finset.add_sum_erase Finset.univ
        (fun c ↦ ((C.labelGraph c).neighborFinset y ∩ B).card) (Finset.mem_univ c₀)
      have hle := hdeg_B_c₀ y hy
      omega
    calc
      a * (N - k + 1) = ∑ _y ∈ A, (N - k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ A, ∑ c ∈ Finset.univ.erase c₀, ((C.labelGraph c).neighborFinset y ∩ B).card :=
          Finset.sum_le_sum hy_non
      _ = ∑ c ∈ Finset.univ.erase c₀, ∑ y ∈ A, ((C.labelGraph c).neighborFinset y ∩ B).card :=
          Finset.sum_comm
      _ = ∑ c ∈ Finset.univ.erase c₀, crossEdgeCount (C.labelGraph c) A B :=
          Finset.sum_congr rfl fun c _ ↦ (crossEdgeCount_def _ _ _).symm
  have her_card : (Finset.univ.erase c₀ : Finset (Fin r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  have her_ne : (Finset.univ.erase c₀ : Finset (Fin r)).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hex_c₁ : ∃ c₁ ∈ Finset.univ.erase c₀,
      a * (N - k + 1) ≤ (r - 1) * crossEdgeCount (C.labelGraph c₁) A B := by
    by_contra hall
    push Not at hall
    have hlt : (r - 1) * (a * (N - k + 1)) < (r - 1) * (a * (N - k + 1)) := by
      calc
        (r - 1) * (a * (N - k + 1))
            ≤ (r - 1) * ∑ c ∈ Finset.univ.erase c₀, crossEdgeCount (C.labelGraph c) A B :=
              Nat.mul_le_mul_left _ hsum_non_c₀
        _ = ∑ c ∈ Finset.univ.erase c₀, (r - 1) * crossEdgeCount (C.labelGraph c) A B :=
              Finset.mul_sum _ _ _
        _ < ∑ _c ∈ Finset.univ.erase c₀, (a * (N - k + 1)) :=
              Finset.sum_lt_sum_of_nonempty her_ne hall
        _ = (r - 1) * (a * (N - k + 1)) := by
              rw [Finset.sum_const, smul_eq_mul, her_card]
    exact lt_irrefl _ hlt
  obtain ⟨c₁, -, hc₁⟩ := hex_c₁
  set E := crossEdgeCount (C.labelGraph c₁) A B
  let degB : Fin N → ℕ := fun y ↦ ((C.labelGraph c₁).neighborFinset y ∩ B).card
  let degA : Fin N → ℕ := fun w ↦ ((C.labelGraph c₁).neighborFinset w ∩ A).card
  have hsum_degB : ∑ y ∈ A, degB y = E := (crossEdgeCount_def _ _ _).symm
  have hsum_degA : ∑ w ∈ B, degA w = E := by
    rw [← crossEdgeCount_def, crossEdgeCount_comm]
  have hedge_sum_le : (∑ y ∈ A, degB y ^ 2) + (∑ w ∈ B, degA w ^ 2) ≤ (k - 1) * E := by
    have hpair : ∀ y ∈ A, ∀ w ∈ B, (C.labelGraph c₁).Adj y w → degB y + degA w ≤ k - 1 := by
      intro y _ w _ hyw
      have hdisj : Disjoint ((C.labelGraph c₁).neighborFinset y ∩ B)
          ((C.labelGraph c₁).neighborFinset w ∩ A) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjAB.symm
      have hsub : ((C.labelGraph c₁).neighborFinset y ∩ B) ∪
          ((C.labelGraph c₁).neighborFinset w ∩ A) ⊆
          (C.labelGraph c₁).neighborFinset y ∪ (C.labelGraph c₁).neighborFinset w :=
        Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left
      calc
        degB y + degA w
            = (((C.labelGraph c₁).neighborFinset y ∩ B) ∪
                ((C.labelGraph c₁).neighborFinset w ∩ A)).card :=
              (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ ((C.labelGraph c₁).neighborFinset y ∪ (C.labelGraph c₁).neighborFinset w).card :=
              Finset.card_le_card hsub
        _ ≤ k - 1 := hbound c₁ y w hyw
    have hfiltB : ∀ y : Fin N, B.filter (fun w ↦ (C.labelGraph c₁).Adj y w) =
        (C.labelGraph c₁).neighborFinset y ∩ B := fun y ↦ by
      ext w; simp [mem_neighborFinset, and_comm]
    have hfiltA : ∀ w : Fin N, A.filter (fun y ↦ (C.labelGraph c₁).Adj y w) =
        (C.labelGraph c₁).neighborFinset w ∩ A := fun w ↦ by
      ext y; simp [mem_neighborFinset, adj_comm, and_comm]
    have h1 : ∑ y ∈ A, degB y ^ 2 =
        ∑ y ∈ A, ∑ w ∈ B, if (C.labelGraph c₁).Adj y w then degB y else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          hfiltB y, sq]
    have h2 : ∑ w ∈ B, degA w ^ 2 =
        ∑ y ∈ A, ∑ w ∈ B, if (C.labelGraph c₁).Adj y w then degA w else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          hfiltA w, sq]
    have h3 : (k - 1) * E =
        ∑ y ∈ A, ∑ w ∈ B, if (C.labelGraph c₁).Adj y w then (k - 1) else 0 := by
      rw [← hsum_degB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          hfiltB y, mul_comm]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    split_ifs with hadj
    · exact hpair y hy w hw hadj
    · simp
  have hcsA : E ^ 2 ≤ a * ∑ y ∈ A, degB y ^ 2 := by
    rw [← hsum_degB]; exact sq_sum_le_card_mul_sum_sq
  have hcsB : E ^ 2 ≤ b * ∑ w ∈ B, degA w ^ 2 := by
    rw [← hsum_degA]; exact sq_sum_le_card_mul_sum_sq
  have hE_pos : 0 < E := by
    have hN_pos : 0 < N - k + 1 := by omega
    have hprod_pos : 0 < a * (N - k + 1) := Nat.mul_pos ha_pos hN_pos
    have : 0 < (r - 1) * E := lt_of_lt_of_le hprod_pos hc₁
    exact Nat.pos_of_mul_pos_left this
  have hmain_E : (a + b) * E ≤ a * b * (k - 1) := by
    have hmul : (a + b) * E ^ 2 ≤ a * b * (k - 1) * E := by
      calc
        (a + b) * E ^ 2 = b * E ^ 2 + a * E ^ 2 := by ring
        _ ≤ b * (a * ∑ y ∈ A, degB y ^ 2) + a * (b * ∑ w ∈ B, degA w ^ 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left b hcsA) (Nat.mul_le_mul_left a hcsB)
        _ = a * b * ((∑ y ∈ A, degB y ^ 2) + ∑ w ∈ B, degA w ^ 2) := by ring
        _ ≤ a * b * ((k - 1) * E) := Nat.mul_le_mul_left (a * b) hedge_sum_le
        _ = a * b * (k - 1) * E := by ring
    have hmul' : (a + b) * E * E ≤ a * b * (k - 1) * E := by
      simpa [sq, mul_assoc] using hmul
    exact Nat.le_of_mul_le_mul_right hmul' hE_pos
  have hstep1 : (a + b) * (N - k + 1) ≤ (r - 1) * b * (k - 1) := by
    have hmul : a * ((a + b) * (N - k + 1)) ≤ a * ((r - 1) * b * (k - 1)) := by
      calc
        a * ((a + b) * (N - k + 1)) = (a + b) * (a * (N - k + 1)) := by ring
        _ ≤ (a + b) * ((r - 1) * E) := Nat.mul_le_mul_left _ hc₁
        _ = (r - 1) * ((a + b) * E) := by ring
        _ ≤ (r - 1) * (a * b * (k - 1)) := Nat.mul_le_mul_left _ hmain_E
        _ = a * ((r - 1) * b * (k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul ha_pos
  have hrb : r * b ≤ (r - 1) * (a + b) := by
    have hra : a + b ≤ r * a := by rw [hab, ha_eq]; exact hc₀
    zify [show 1 ≤ r by omega] at hra ⊢
    nlinarith
  have hab_pos : 0 < a + b := by omega
  have hfinal : r * (N - k + 1) ≤ (r - 1) ^ 2 * (k - 1) := by
    have hmul : (a + b) * (r * (N - k + 1)) ≤ (a + b) * ((r - 1) ^ 2 * (k - 1)) := by
      calc
        (a + b) * (r * (N - k + 1)) = r * ((a + b) * (N - k + 1)) := by ring
        _ ≤ r * ((r - 1) * b * (k - 1)) := Nat.mul_le_mul_left r hstep1
        _ = (r - 1) * (r * b) * (k - 1) := by ring
        _ ≤ (r - 1) * ((r - 1) * (a + b)) * (k - 1) :=
            Nat.mul_le_mul_right (k - 1) (Nat.mul_le_mul_left (r - 1) hrb)
        _ = (a + b) * ((r - 1) ^ 2 * (k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hab_pos
  omega

/-- Multicolor upper bound for balanced double stars: for all `r ≥ 2` and `n : ℕ`,
`R_r(S_{n,n}) ≤ (2 * r - 1) * n + (2 * r - 2) = (r - 1/2) * (2n + 2) - 1`. -/
theorem thm_main1 (r n : ℕ) (hr : 2 ≤ r) :
    edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ≤ (2 * r - 1) * n + (2 * r - 2) := by
  classical
  set N : ℕ := (2 * r - 1) * n + (2 * r - 2)
  rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
  intro C
  have hN_lall : (2 * r - 1) * n + 2 ≤ N := by dsimp only [N]; omega
  rcases lemma_emptyLall hr hN_lall C with ⟨c, hc⟩ | hdeg
  · exact ⟨c, hc ⟨(n, n), by omega⟩⟩
  · have hkN : 2 * n + 2 ≤ N := by
      dsimp only [N]
      have h1 : 3 ≤ 2 * r - 1 := by omega
      have h2 : 2 ≤ 2 * r - 2 := by omega
      nlinarith
    have hcs : (r - 1) ^ 2 * (2 * n + 2 - 1) < r * (N - (2 * n + 2) + 1) := by
      have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
      rw [hsub]
      zify [show 1 ≤ r by omega, hkN]
      dsimp only [N]
      zify [show 1 ≤ 2 * r by omega, show 2 ≤ 2 * r by omega]
      nlinarith
    have hfam : IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin N))
        (fun p : {p : ℕ × ℕ // p.1 + p.2 + 2 = 2 * n + 2} ↦ doubleStar p.1.1 p.1.2) :=
      (doubleStarFamilyEdgeRamseyNumber_le_iff (by omega : 2 ≤ 2 * n + 2)).mp
        (cauchy_schwarz_doubleStar hr (by omega) hkN hcs)
    obtain ⟨c, p, hp⟩ := (isGraphFamilyEdgeRamsey_iff).mp hfam C
    obtain ⟨u, v, huv, hcard⟩ :=
      (exists_doubleStar_isContained_iff (by omega : 2 ≤ 2 * n + 2)).mp ⟨p, hp⟩
    refine ⟨c, doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
      ⟨u, v, huv, (hdeg c u).1, (hdeg c v).1, by omega⟩⟩

end MainTheorem

end Papers.arxiv_2403_05677
