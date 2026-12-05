module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.HolyerCompleteHelpers
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# Completeness and Combinatorial Equivalence of the Holyer Reduction (`arXiv:2404.10023`, §3)

This module proves:
1. `holyer_complete`: given a satisfying assignment `σ` for a valid annotated formula,
   `buildHolyerGraph N clauses ∈ TriangleEdgePartition` via an edge-ownership decomposition over
   variable tori `T_v`, `3`-clause buffer tori `T_aux`, and `K_{2,2,2}` / `K_9` clause cores.
2. `mem_triangleEdgePartition_threeSATThreeToK3EdgePart_iff`:
   `threeSATThreeToK3EdgePart φ ∈ TriangleEdgePartition ↔ φ ∈ ThreeSATThree`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Logic.PL Cslib.Complexity Finset



private theorem k222Port0_adj {a b : Fin 6} (ha : a ∈ k222Port 0) (hb : b ∈ k222Port 0)
    (hne : a ≠ b) : (a.1 + 3) % 6 ≠ b.1 := by
  revert a b ha hb hne; decide

private theorem k222Port1_adj {a b : Fin 6} (ha : a ∈ k222Port 1) (hb : b ∈ k222Port 1)
    (hne : a ≠ b) : (a.1 + 3) % 6 ≠ b.1 := by
  revert a b ha hb hne; decide

private theorem k222Port_disj {a : Fin 6} (h0 : a ∈ k222Port 0) (h1 : a ∈ k222Port 1) :
    False := by
  revert a h0 h1; decide

private theorem k9Port0_disj1 {a : Fin 9} (h0 : a ∈ k9Port 0) (h1 : a ∈ k9Port 1) :
    False := by
  revert a h0 h1; decide

private theorem k9Port0_disj2 {a b : Fin 9} (ha0 : a ∈ k9Port 0) (hb0 : b ∈ k9Port 0)
    (ha2 : a ∈ k9Port 2) (hb2 : b ∈ k9Port 2) (hne : a ≠ b) :
    False := by
  revert a b ha0 hb0 ha2 hb2 hne; decide

private theorem k9Port1_disj2 {a : Fin 9} (h1 : a ∈ k9Port 1) (h2 : a ∈ k9Port 2) :
    False := by
  revert a h1 h2; decide

private theorem k222Port1_of_not_port0 {a : Fin 6} (h : a ∉ k222Port 0) : a ∈ k222Port 1 := by
  revert a h; decide

private theorem torus_port0_both (u w : TorusV) (hadj : torusGraph.Adj u w)
    (hu : torusToNat u ∈ ({0, 3, 4, 6, 7, 10} : Finset ℕ))
    (hw : torusToNat w ∈ ({0, 3, 4, 6, 7, 10} : Finset ℕ)) :
    (u ∈ torusPortTri true 0 ∧ w ∈ torusPortTri true 0) ∨
    (u ∈ torusPortTri false 0 ∧ w ∈ torusPortTri false 0) := by
  have hu' : u = (0, 0) ∨ u = (0, 3) ∨ u = (0, 4) ∨ u = (1, 0) ∨ u = (1, 1) ∨ u = (1, 4) := by
    rcases u with ⟨u1, u2⟩
    fin_cases u1 <;> fin_cases u2 <;> simp [torusToNat_def] at hu ⊢
  have hw' : w = (0, 0) ∨ w = (0, 3) ∨ w = (0, 4) ∨ w = (1, 0) ∨ w = (1, 1) ∨ w = (1, 4) := by
    rcases w with ⟨w1, w2⟩
    fin_cases w1 <;> fin_cases w2 <;> simp [torusToNat_def] at hw ⊢
  rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hadj <;> decide

private theorem k9_nonport_5455 (a b : Fin 9) (hne : a ≠ b)
    (ht0 : ¬ (a ∈ k9Port 0 ∧ b ∈ k9Port 0))
    (ht1 : ¬ (a ∈ k9Port 1 ∧ b ∈ k9Port 1))
    (ht2 : ¬ (a ∈ k9Port 2 ∧ b ∈ k9Port 2))
    (h01 : ¬ (a ∈ k9Port 0 ∧ b ∈ k9Port 1))
    (h10 : ¬ (a ∈ k9Port 1 ∧ b ∈ k9Port 0))
    (h8 : ¬ (a = 8 ∨ b = 8)) :
    ((a = 6 ∨ a = 7) ∧ b ∈ ({1, 2, 3, 4, 5} : Finset (Fin 9))) ∨
    ((b = 6 ∨ b = 7) ∧ a ∈ ({1, 2, 3, 4, 5} : Finset (Fin 9))) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hne
    | exact absurd (by decide) ht0
    | exact absurd (by decide) ht1
    | exact absurd (by decide) ht2
    | exact absurd (by decide) h01
    | exact absurd (by decide) h10
    | exact absurd (by decide) h8
    | decide

private abbrev HolyerV (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ))) :=
  {u // u ∈ (buildHolyerGraph N clauses).vertices}

private def holyerVarEmb (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ)))
    (v : ℕ) (hv : v < N) (u : TorusV) : HolyerV N clauses :=
  ⟨54 * v + torusToNat u, by simp [buildHolyerGraph_def]; have := torusToNat_lt u; omega⟩

private theorem holyerVarEmb_inj (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ)))
    (v : ℕ) (hv : v < N) : Function.Injective (holyerVarEmb N clauses v hv) := fun _ _ h =>
  torusToNat_injective (by have := congrArg Subtype.val h; dsimp [holyerVarEmb] at this; omega)

private def holyerK222Emb (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ)))
    (l₀ l₁ : ℕ × Bool × ℕ) (h0 : l₀.1 < N) (h1 : l₁.1 < N) : Fin 6 → HolyerV N clauses :=
  let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
  let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
  fun i => ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i, by
    have hp := portVertsNat_lt (s := l₀.2.2) h0 l₀.2.1
    have hq := portVertsNat_lt (s := l₁.2.2) h1 l₁.2.1
    simp only [buildHolyerGraph_def, List.mem_range]
    fin_cases i <;> simp [k222VertMap_def, p, q] <;> omega⟩

private noncomputable def holyerVarFam (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ)))
    (σ : ℕ → Bool) (v : Fin N) : Finset (Finset (HolyerV N clauses)) :=
  (torusStateFamily (σ v.1) (fun s => !portUsed clauses v.1 (σ v.1) s)).image
    fun Q => Q.image (holyerVarEmb N clauses v.1 v.2)

private noncomputable def holyerAuxFam {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool) (j : Fin clauses.length) :
    Finset (Finset (HolyerV N clauses)) :=
  match hc : clauses.getD j.1 [] with
  | [l₀, _, l₂] =>
    let b2 := decide (σ l₂.1 ≠ l₂.2.1)
    have hc_mem : clauses.getD j.1 [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
    let base := 54 * N + 57 * j.1
    let auxEmb : TorusV → HolyerV N clauses := fun u =>
      ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat u), by
        simp only [buildHolyerGraph_def, List.mem_range]
        have h0 := portVertsNat_lt (s :=
          l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
        have h2 := portVertsNat_lt (s :=
          l₂.2.2) (hval.2.1 _ hc_mem l₂ (by rw [hc]; simp)).1 l₂.2.1
        exact auxVertMap_lt j.2 h0.1 h2.1 h2.2.1 h2.2.2 (torusToNat_lt u)⟩
    (torusStateFamily (!b2) (fun s => decide (s.1 ≠ 0))).image fun Q => Q.image auxEmb
  | _ => ∅

private noncomputable def holyerCoreFam {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool)
    (hσ : ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1) (j : Fin clauses.length) :
    Finset (Finset (HolyerV N clauses)) :=
  match hc : clauses.getD j.1 [] with
  | [l₀, l₁] =>
    let b0 := decide (σ l₀.1 ≠ l₀.2.1)
    let b1 := decide (σ l₁.1 ≠ l₁.2.1)
    have hc_mem : clauses.getD j.1 [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
    have hnot : ¬ (b0 = true ∧ b1 = true) := by
      rintro ⟨h0, h1⟩
      simp only [b0, b1, decide_eq_true_eq] at h0 h1
      obtain ⟨l, hl, hval_l⟩ := hσ _ hc_mem
      rw [hc] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact h0 hval_l
      · exact h1 hval_l
    let P2 := Classical.choose (k222MinusPorts_partitionable hnot)
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
    let emb6 : Fin 6 → HolyerV N clauses := fun i =>
      ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i, by
        simp only [buildHolyerGraph_def, List.mem_range]
        have h0 := portVertsNat_lt (s :=
          l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
        have h1 := portVertsNat_lt (s :=
          l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)).1 l₁.2.1
        fin_cases i <;> simp [k222VertMap_def, p, q] <;> omega⟩
    P2.image fun Q => Q.image emb6
  | [l₀, l₁, l₂] =>
    let b0 := decide (σ l₀.1 ≠ l₀.2.1)
    let b1 := decide (σ l₁.1 ≠ l₁.2.1)
    let b2 := decide (σ l₂.1 ≠ l₂.2.1)
    have hc_mem : clauses.getD j.1 [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
    have hnot : ¬ (b0 = true ∧ b1 = true ∧ b2 = true) := by
      rintro ⟨h0, h1, h2⟩
      simp only [b0, b1, b2, decide_eq_true_eq] at h0 h1 h2
      obtain ⟨l, hl, hval_l⟩ := hσ _ hc_mem
      rw [hc] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact h0 hval_l
      · exact h1 hval_l
      · exact h2 hval_l
    let P9 := Classical.choose (k9MinusPorts_partitionable hnot)
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
    let base := 54 * N + 57 * j.1
    let k9Emb : Fin 9 → HolyerV N clauses := fun i =>
      ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1, by
        simp only [buildHolyerGraph_def, List.mem_range]
        have h0 := portVertsNat_lt (s :=
          l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
        have h1 := portVertsNat_lt (s :=
          l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)).1 l₁.2.1
        exact k9VertMap_lt j.2 h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2⟩
    P9.image fun Q => Q.image k9Emb
  | _ => ∅

private noncomputable def holyerPieceFam {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool)
    (hσ : ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1) :
    Fin N ⊕ (Fin clauses.length × Bool) → Finset (Finset (HolyerV N clauses))
  | Sum.inl v => holyerVarFam N clauses σ v
  | Sum.inr (j, false) => holyerAuxFam hval σ j
  | Sum.inr (j, true) => holyerCoreFam hval σ hσ j

private theorem holyerPieceFam_valid {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool)
    (hσ : ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1)
    (α : Fin N ⊕ (Fin clauses.length × Bool)) :
    (∀ Q ∈ holyerPieceFam hval σ hσ α, (buildHolyerGraph N clauses).induced.IsNClique 3 Q) ∧
    (∀ Q₁ ∈ holyerPieceFam hval σ hσ α, ∀ Q₂ ∈ holyerPieceFam hval σ hσ α,
      Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1) ∧
    (∀ Q ∈ holyerPieceFam hval σ hσ α, ∀ x ∈ Q, ∀ y ∈ Q,
      x ≠ y → HolyerOwns N clauses σ α x.1 y.1) := by
  classical
  let V := HolyerV N clauses
  let G := (buildHolyerGraph N clauses).induced
  let varEmb := holyerVarEmb N clauses
  have hvarEmb_inj : ∀ v (hv : v < N), Function.Injective (varEmb v hv) :=
    holyerVarEmb_inj N clauses
  let varFam := holyerVarFam N clauses σ
  let auxFam := holyerAuxFam hval σ
  let coreFam := holyerCoreFam hval σ hσ
  let pieceFam := holyerPieceFam hval σ hσ
  let Owns := HolyerOwns N clauses σ
  change (∀ Q ∈ pieceFam α, G.IsNClique 3 Q) ∧
    (∀ Q₁ ∈ pieceFam α, ∀ Q₂ ∈ pieceFam α, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1) ∧
    (∀ Q ∈ pieceFam α, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Owns α x.1 y.1)
  rcases α with v | ⟨j, b⟩
  · -- `Sum.inl v` (`varFam v`)
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      simp only [pieceFam, holyerPieceFam, holyerVarFam, Finset.mem_image] at hQ
      obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
      have hcl0 := (torusStateFamily_valid (σ v.1) _).1 Q₀ hQ₀
      refine ⟨?_, by rw [Finset.card_image_of_injective _ (hvarEmb_inj v.1 v.2), hcl0.2]⟩
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      have hab : torusGraph.Adj a b := hcl0.1 ha hb (fun h => hxy (congrArg _ h))
      have hnot_del : ∀ u w : TorusV, u ∈ Q₀ → w ∈ Q₀ → u ≠ w →
          isDeletedUnitEdge clauses v.1 (torusToNat u) (torusToNat w) = false := by
        intro u w hu hw hne_uw
        by_contra hdel
        have ht : isDeletedUnitEdge clauses v.1 (torusToNat u) (torusToNat w) = true :=
          Bool.eq_true_of_not_eq_false hdel
        simp only [isDeletedUnitEdge_def, List.any_eq_true] at ht
        obtain ⟨c, hc, hm⟩ := ht
        rcases c with _ | ⟨l, _ | _⟩
        · cases hm
        · simp only [Bool.and_eq_true, beq_iff_eq] at hm
          have hv_eq : l.1 = v.1 := hm.1.1
          have hs : l.2.2 < 3 := (hval.2.1 _ hc l (by simp)).2
          have hu_p := (inLocalPort_iff l.2.1 ⟨l.2.2, hs⟩ u).mp hm.1.2
          have hw_p := (inLocalPort_iff l.2.1 ⟨l.2.2, hs⟩ w).mp hm.2
          have hpol_eq : l.2.1 = σ v.1 := by
            obtain ⟨l', hl', hval'⟩ := hσ [l] hc
            simp only [List.mem_singleton] at hl'; subst hl'; rw [← hv_eq]; exact hval'.symm
          have hused : portUsed clauses v.1 (σ v.1) ⟨l.2.2, hs⟩ = true := by
            simp only [portUsed_def, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨[l], hc, l, by simp, ⟨hv_eq, hpol_eq⟩, rfl⟩
          have hle1 := (torusStateFamily_covers (σ v.1)
            (fun s => !portUsed clauses v.1 (σ v.1) s)).2.2.2
            ⟨l.2.2, hs⟩ (by simp [hused]) Q₀ hQ₀
          have hsub : ({u, w} : Finset TorusV) ⊆ Q₀ ∩ torusPortTri (σ v.1) ⟨l.2.2, hs⟩ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu, hpol_eq ▸ hu_p⟩
            · exact Finset.mem_inter.mpr ⟨hw, hpol_eq ▸ hw_p⟩
          have h2 : 2 ≤ (Q₀ ∩ torusPortTri (σ v.1) ⟨l.2.2, hs⟩).card :=
            calc 2 = ({u, w} : Finset TorusV).card := (Finset.card_pair hne_uw).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
        · cases hm
      exact varTorus_adj_in_holyer v.2 hab
        ⟨hnot_del a b ha hb (fun h => hxy (congrArg _ h)),
         hnot_del b a hb ha (fun h => hxy (congrArg _ h).symm)⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      simp only [pieceFam, holyerPieceFam, holyerVarFam, Finset.mem_image] at hQ₁ hQ₂
      obtain ⟨A, hA, rfl⟩ := hQ₁; obtain ⟨B, hB, rfl⟩ := hQ₂
      have hAB : A ≠ B := fun h => hne (by rw [h])
      rw [← Finset.image_inter _ _ (hvarEmb_inj v.1 v.2),
        Finset.card_image_of_injective _ (hvarEmb_inj v.1 v.2)]
      exact (torusStateFamily_valid (σ v.1) _).2 A hA B hB hAB
    · intro Q hQ x hx y hy hxy
      simp only [pieceFam, holyerPieceFam, holyerVarFam, Finset.mem_image] at hQ
      obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
      rw [Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (congrArg _ h)
      have ha_lt := torusToNat_lt a; have hb_lt := torusToNat_lt b
      refine ⟨by dsimp [varEmb, holyerVarEmb]; omega, by dsimp [varEmb, holyerVarEmb]; omega,
        by dsimp [varEmb, holyerVarEmb]; omega, by dsimp [varEmb, holyerVarEmb]; omega, ?_⟩
      intro s hused ⟨hpa, hpb⟩
      have hmoda : (varEmb v.1 v.2 a).1 % 54 = torusToNat a := by
        dsimp [varEmb, holyerVarEmb]; omega
      have hmodb : (varEmb v.1 v.2 b).1 % 54 = torusToNat b := by
        dsimp [varEmb, holyerVarEmb]; omega
      rw [hmoda] at hpa; rw [hmodb] at hpb
      have hma := (inLocalPort_iff (σ v.1) s a).mp hpa
      have hmb := (inLocalPort_iff (σ v.1) s b).mp hpb
      have hle1 := (torusStateFamily_covers (σ v.1)
        (fun s => !portUsed clauses v.1 (σ v.1) s)).2.2.2
        s (by simp [hused]) Q₀ hQ₀
      have hsub : ({a, b} : Finset TorusV) ⊆ Q₀ ∩ torusPortTri (σ v.1) s := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;>
          exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have h2 : 2 ≤ (Q₀ ∩ torusPortTri (σ v.1) s).card :=
        calc 2 = ({a, b} : Finset TorusV).card := (Finset.card_pair hab).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
  · cases b
    · -- `Sum.inr (j, false)` (`auxFam j`)
      dsimp only [pieceFam, holyerPieceFam, auxFam, holyerAuxFam]
      split
      · rename_i l₀ l₁ l₂ hc
        have hc_mem : clauses.getD j.1 [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
        have hl0 := hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)
        have hl2 := hval.2.1 _ hc_mem l₂ (by rw [hc]; simp)
        have hp_lt := portVertsNat_lt (s := l₀.2.2) hl0.1 l₀.2.1
        have hr_lt := portVertsNat_lt (s := l₂.2.2) hl2.1 l₂.2.1
        have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
        have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
        have hr_nd := localPortVerts_nodup l₂.2.1 l₂.2.2
        have hv02 : l₀.1 ≠ l₂.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          exact hnd.1.2
        let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
        let base := 54 * N + 57 * j.1
        let auxEmb : TorusV → V := fun u =>
          ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat u), by
            simp only [buildHolyerGraph_def, List.mem_range]
            exact auxVertMap_lt j.2 hp_lt.1 hr_lt.1 hr_lt.2.1 hr_lt.2.2 (torusToNat_lt u)⟩
        have haux_inj : Function.Injective auxEmb := fun a b h =>
          torusToNat_injective (auxVertMap_inj hp_lt.1 hr_lt.1 hr_lt.2.1 hr_lt.2.2
            (by intro he; exact hv02 (by omega)) (by intro he; exact hv02 (by omega))
            (by intro he; exact hv02 (by omega))
            (by dsimp [r, portVertsNat_def]; omega) (by dsimp [r, portVertsNat_def]; omega)
            (by dsimp [r, portVertsNat_def]; omega) (torusToNat_lt a) (torusToNat_lt b)
            (congrArg Subtype.val h))
        refine ⟨?_, ?_, ?_⟩
        · intro Q hQ
          simp only [Finset.mem_image] at hQ
          obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
          have hcl0 := (torusStateFamily_valid (!decide (σ l₂.1 ≠ l₂.2.1)) _).1 Q₀ hQ₀
          refine ⟨?_, by rw [Finset.card_image_of_injective _ haux_inj, hcl0.2]⟩
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          exact aux_torus_adj_in_holyer hval j.2 hc
            (hcl0.1 ha hb fun h => hxy (congrArg auxEmb h))
        · intro Q₁ hQ₁ Q₂ hQ₂ hne
          simp only [Finset.mem_image] at hQ₁ hQ₂
          obtain ⟨A, hA, rfl⟩ := hQ₁; obtain ⟨B, hB, rfl⟩ := hQ₂
          have hAB : A ≠ B := fun h => hne (by rw [h])
          rw [← Finset.image_inter _ _ haux_inj, Finset.card_image_of_injective _ haux_inj]
          exact (torusStateFamily_valid (!decide (σ l₂.1 ≠ l₂.2.1)) _).2 A hA B hB hAB
        · intro Q hQ x hx y hy hxy
          simp only [Finset.mem_image] at hQ
          obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
          rw [Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          have hab : a ≠ b := fun h => hxy (congrArg auxEmb h)
          have hadj_ab : torusGraph.Adj a b :=
            ((torusStateFamily_valid (!decide (σ l₂.1 ≠ l₂.2.1)) _).1 Q₀ hQ₀).1 ha hb hab
          have hbound : ∀ t : TorusV, (auxEmb t).1 < 54 * N ∨
              (base ≤ (auxEmb t).1 ∧ (auxEmb t).1 < base + 56) := by
            intro t; have := torusToNat_lt t
            dsimp [auxEmb, auxVertMap_def, p, r]; split_ifs <;> omega
          refine ⟨l₀, l₁, l₂, hc, hbound a, hbound b, ?_⟩
          by_cases ha_int : torusToNat a ∉ ({0, 3, 4, 6, 7, 10} : Finset ℕ)
          · right; right; left
            have := torusToNat_lt a
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_int
            rcases ha_int with ⟨h0, h3, h4, h6, h7, h10⟩
            dsimp [auxEmb, auxVertMap_def, p, r, base]
            split_ifs <;> simp only [beq_iff_eq] at * <;> omega
          · by_cases hb_int : torusToNat b ∉ ({0, 3, 4, 6, 7, 10} : Finset ℕ)
            · right; right; right
              have := torusToNat_lt b
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_int
              rcases hb_int with ⟨h0, h3, h4, h6, h7, h10⟩
              dsimp [auxEmb, auxVertMap_def, p, r, base]
              split_ifs <;> simp only [beq_iff_eq] at * <;> omega
            · push Not at ha_int hb_int
              -- Both `a, b ∈ U(0,0) ∪ D(0,3)` and adjacent in `torusGraph`, so both in `U(0,0)`
              -- or both in `D(0,3)`!
              have hboth := torus_port0_both a b hadj_ab ha_int hb_int
              rcases hboth with ⟨haU, hbU⟩ | ⟨haD, hbD⟩
              · -- Both in `U(0,0) = {0, 6, 7}`: `σ l₂.1 ≠ l₂.2.1`
                -- (else `keep 0 = false` in `U`-state)!
                right; left
                have hne_σ : σ l₂.1 ≠ l₂.2.1 := by
                  intro heq
                  have hval_t : (!decide (σ l₂.1 ≠ l₂.2.1)) = true := by simp [heq]
                  have hle1 := (torusStateFamily_covers (!decide (σ l₂.1 ≠ l₂.2.1))
                    (fun s => decide (s.1 ≠ 0))).2.2.2 0 (by decide) Q₀ hQ₀
                  rw [hval_t] at hle1
                  have hsub : ({a, b} : Finset TorusV) ⊆ Q₀ ∩ torusPortTri true 0 := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;>
                      exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
                  have h2 : 2 ≤ (Q₀ ∩ torusPortTri true 0).card :=
                    calc 2 = ({a, b} : Finset TorusV).card := (Finset.card_pair hab).symm
                      _ ≤ _ := Finset.card_le_card hsub
                  omega
                have hmem_t2 : ∀ t : TorusV, t ∈ torusPortTri true 0 →
                    (auxEmb t).1 ∈ ({p.1, base + 54, base + 55} : Finset ℕ) := by
                  intro t ht
                  have ht3 : torusToNat t = 0 ∨ torusToNat t = 6 ∨ torusToNat t = 7 := by
                    revert t ht; decide
                  rcases ht3 with h | h | h <;> simp [auxEmb, auxVertMap_def, h]
                exact ⟨hmem_t2 a haU, hmem_t2 b hbU, hne_σ⟩
              · -- Both in `D(0,3) = {3, 4, 10}`: `σ l₂.1 = l₂.2.1`
                -- (else `keep 0 = false` in `D`-state)!
                left
                have heq_σ : σ l₂.1 = l₂.2.1 := by
                  by_contra hne_σ
                  have hval_f : (!decide (σ l₂.1 ≠ l₂.2.1)) = false := by simp [hne_σ]
                  have hle1 := (torusStateFamily_covers (!decide (σ l₂.1 ≠ l₂.2.1))
                    (fun s => decide (s.1 ≠ 0))).2.2.2 0 (by decide) Q₀ hQ₀
                  rw [hval_f] at hle1
                  have hsub : ({a, b} : Finset TorusV) ⊆ Q₀ ∩ torusPortTri false 0 := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;>
                      exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
                  have h2 : 2 ≤ (Q₀ ∩ torusPortTri false 0).card :=
                    calc 2 = ({a, b} : Finset TorusV).card := (Finset.card_pair hab).symm
                      _ ≤ _ := Finset.card_le_card hsub
                  omega
                have hloc_lt := localPortVerts_lt l₂.2.1 l₂.2.2
                have hmem_l2 : ∀ t : TorusV, t ∈ torusPortTri false 0 →
                  inLitPort N l₂ (auxEmb t).1 := by
                  intro t ht
                  have ht3 : torusToNat t = 3 ∨ torusToNat t = 4 ∨ torusToNat t = 10 := by
                    revert t ht; decide
                  rcases ht3 with h | h | h <;>
                    refine ⟨by simp [auxEmb, auxVertMap_def, h, r]; omega,
                            by simp [auxEmb, auxVertMap_def, h, r]; omega,
                            by simp [auxEmb, auxVertMap_def, h, r, portVertsNat_def,
                              inLocalPort_def,
                              Nat.mod_eq_of_lt hloc_lt.1,
                              Nat.mod_eq_of_lt hloc_lt.2.1, Nat.mod_eq_of_lt hloc_lt.2.2]⟩
                have hma := hmem_l2 a haD; have hmb := hmem_l2 b hbD
                exact ⟨⟨hma.1, hmb.1, hma.2.1, hmb.2.1, hma.2.2, hmb.2.2⟩, heq_σ⟩
      · exact ⟨by simp, by simp, by simp⟩
    · -- `Sum.inr (j, true)` (`coreFam j`)
      dsimp only [pieceFam, holyerPieceFam, coreFam, holyerCoreFam]
      split
      · -- 2-clause `[l₀, l₁]`
        rename_i l₀ l₁ hc
        have hc_mem : clauses.getD j.1 [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
        have hl0 := hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)
        have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
        have hp_lt := portVertsNat_lt (s := l₀.2.2) hl0.1 l₀.2.1
        have hq_lt := portVertsNat_lt (s := l₁.2.2) hl1.1 l₁.2.1
        have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
        have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
        have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
        have hq_nd := localPortVerts_nodup l₁.2.1 l₁.2.2
        have hv01 : l₀.1 ≠ l₁.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.nodup_nil, and_true] at hnd
          exact hnd.1
        let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        let emb6 : Fin 6 → V := fun i =>
          ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i, by
            simp only [buildHolyerGraph_def, List.mem_range]
            fin_cases i <;> simp [k222VertMap_def, p, q] <;> omega⟩
        have hemb6_inj : Function.Injective emb6 := fun a b h =>
          k222VertMap_inj (by dsimp [p, portVertsNat_def]; omega)
            (by dsimp [p, portVertsNat_def]; omega)
            (by dsimp [p, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
            (by dsimp [q, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
            (fun u hu v hv he => by
              simp only [p, q, Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                exact hv01 (by omega)) (congrArg Subtype.val h)
        have hnot : ¬ (decide (σ l₀.1 ≠ l₀.2.1) = true ∧ decide (σ l₁.1 ≠ l₁.2.1) = true) := by
          rintro ⟨h0, h1⟩
          simp only [decide_eq_true_eq] at h0 h1
          obtain ⟨l, hl, hval_l⟩ := hσ _ hc_mem
          rw [hc] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> [exact h0 hval_l; exact h1 hval_l]
        have hspec := Classical.choose_spec (k222MinusPorts_partitionable hnot)
        refine ⟨?_, ?_, ?_⟩
        · intro Q hQ
          simp only [Finset.mem_image] at hQ
          obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
          have hcl0 := hspec.isNClique Q₀ hQ₀
          refine ⟨?_, by rw [Finset.card_image_of_injective _ hemb6_inj, hcl0.2]⟩
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          have hab := hcl0.1 ha hb (fun h => hxy (congrArg emb6 h))
          exact k222_all_adj_in_holyer hval j.2 hc ⟨hab.1, hab.2.1, by simp, by simp⟩
        · intro Q₁ hQ₁ Q₂ hQ₂ hne
          simp only [Finset.mem_image] at hQ₁ hQ₂
          obtain ⟨A, hA, rfl⟩ := hQ₁; obtain ⟨B, hB, rfl⟩ := hQ₂
          have hAB : A ≠ B := fun h => hne (by rw [h])
          rw [← Finset.image_inter _ _ hemb6_inj, Finset.card_image_of_injective _ hemb6_inj]
          exact hspec.edge_disjoint A hA B hB hAB
        · intro Q hQ x hx y hy hxy
          simp only [Finset.mem_image] at hQ
          obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
          rw [Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          have hab := (hspec.isNClique Q₀ hQ₀).1 ha hb (fun h => hxy (congrArg emb6 h))
          have hloc0 := localPortVerts_lt l₀.2.1 l₀.2.2
          have hloc1 := localPortVerts_lt l₁.2.1 l₁.2.2
          have h0_in : ∀ i : Fin 6, i ∈ k222Port 0 → inLitPort N l₀ (emb6 i).1 := by
            intro i hi; fin_cases i
            · exact ⟨hp_lt.1, hp_div.1, by simp [emb6, k222VertMap_def, p, portVertsNat_def,
                inLocalPort_def,
                Nat.mod_eq_of_lt hloc0.1]⟩
            · exact absurd hi (by decide)
            · exact ⟨hp_lt.2.1, hp_div.2.1, by simp [emb6, k222VertMap_def, p, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc0.2.1]⟩
            · exact absurd hi (by decide)
            · exact ⟨hp_lt.2.2, hp_div.2.2, by simp [emb6, k222VertMap_def, p, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc0.2.2]⟩
            · exact absurd hi (by decide)
          have h1_in : ∀ i : Fin 6, i ∈ k222Port 1 → inLitPort N l₁ (emb6 i).1 := by
            intro i hi; fin_cases i
            · exact absurd hi (by decide)
            · exact ⟨hq_lt.1, hq_div.1, by simp [emb6, k222VertMap_def, q, portVertsNat_def,
                inLocalPort_def,
                Nat.mod_eq_of_lt hloc1.1]⟩
            · exact absurd hi (by decide)
            · exact ⟨hq_lt.2.1, hq_div.2.1, by simp [emb6, k222VertMap_def, q, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc1.2.1]⟩
            · exact absurd hi (by decide)
            · exact ⟨hq_lt.2.2, hq_div.2.2, by simp [emb6, k222VertMap_def, q, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc1.2.2]⟩
          left; refine ⟨l₀, l₁, hc, ?_⟩
          by_cases ha0 : a ∈ k222Port 0
          · by_cases hb0 : b ∈ k222Port 0
            · left
              have hσ0 : σ l₀.1 = l₀.2.1 := by
                by_contra hne0
                exact hab.2.2.1 ⟨by simp [hne0], ha0, hb0⟩
              have ma := h0_in a ha0; have mb := h0_in b hb0
              exact ⟨⟨ma.1, mb.1, ma.2.1, mb.2.1, ma.2.2, mb.2.2⟩, hσ0⟩
            · right; right; left
              have hb1 : b ∈ k222Port 1 := k222Port1_of_not_port0 hb0
              exact ⟨h0_in a ha0, h1_in b hb1⟩
          · have ha1 : a ∈ k222Port 1 := k222Port1_of_not_port0 ha0
            by_cases hb0 : b ∈ k222Port 0
            · right; right; right
              exact ⟨h1_in a ha1, h0_in b hb0⟩
            · right; left
              have hb1 : b ∈ k222Port 1 := k222Port1_of_not_port0 hb0
              have hσ1 : σ l₁.1 = l₁.2.1 := by
                by_contra hne1
                exact hab.2.2.2 ⟨by simp [hne1], ha1, hb1⟩
              have ma := h1_in a ha1; have mb := h1_in b hb1
              exact ⟨⟨ma.1, mb.1, ma.2.1, mb.2.1, ma.2.2, mb.2.2⟩, hσ1⟩
      · -- 3-clause `[l₀, l₁, l₂]`
        rename_i l₀ l₁ l₂ hc
        have hc_mem : clauses.getD j.1 [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
        have hl0 := hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)
        have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
        have hp_lt := portVertsNat_lt (s := l₀.2.2) hl0.1 l₀.2.1
        have hq_lt := portVertsNat_lt (s := l₁.2.2) hl1.1 l₁.2.1
        have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
        have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
        have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
        have hq_nd := localPortVerts_nodup l₁.2.1 l₁.2.2
        have hv01 : l₀.1 ≠ l₁.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          exact hnd.1.1
        let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        let base := 54 * N + 57 * j.1
        let k9Emb : Fin 9 → V := fun i =>
          ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1, by
            simp only [buildHolyerGraph_def, List.mem_range]
            exact k9VertMap_lt j.2 hp_lt.1 hp_lt.2.1 hp_lt.2.2 hq_lt.1 hq_lt.2.1 hq_lt.2.2⟩
        have hk9_inj : Function.Injective k9Emb := fun a b h =>
          k9VertMap_inj hp_lt.1 hp_lt.2.1 hp_lt.2.2 hq_lt.1 hq_lt.2.1 hq_lt.2.2
            (by dsimp [p, portVertsNat_def]; omega) (by dsimp [p, portVertsNat_def]; omega)
            (by dsimp [p, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
            (by dsimp [q, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
            (fun u hu v hv he => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
                exact hv01 (by omega)) (congrArg Subtype.val h)
        have hnot : ¬ (decide (σ l₀.1 ≠ l₀.2.1) = true ∧ decide (σ l₁.1 ≠ l₁.2.1) = true ∧
            decide (σ l₂.1 ≠ l₂.2.1) = true) := by
          rintro ⟨h0, h1, h2⟩
          simp only [decide_eq_true_eq] at h0 h1 h2
          obtain ⟨l, hl, hval_l⟩ := hσ _ hc_mem
          rw [hc] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> [exact h0 hval_l; exact h1 hval_l; exact h2 hval_l]
        have hspec := Classical.choose_spec (k9MinusPorts_partitionable hnot)
        refine ⟨?_, ?_, ?_⟩
        · intro Q hQ
          simp only [Finset.mem_image] at hQ
          obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
          have hcl0 := hspec.isNClique Q₀ hQ₀
          refine ⟨?_, by rw [Finset.card_image_of_injective _ hk9_inj, hcl0.2]⟩
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          exact k9_all_adj_in_holyer hval j.2 hc (fun h => hxy (congrArg k9Emb h))
        · intro Q₁ hQ₁ Q₂ hQ₂ hne
          simp only [Finset.mem_image] at hQ₁ hQ₂
          obtain ⟨A, hA, rfl⟩ := hQ₁; obtain ⟨B, hB, rfl⟩ := hQ₂
          have hAB : A ≠ B := fun h => hne (by rw [h])
          rw [← Finset.image_inter _ _ hk9_inj, Finset.card_image_of_injective _ hk9_inj]
          exact hspec.edge_disjoint A hA B hB hAB
        · intro Q hQ x hx y hy hxy
          simp only [Finset.mem_image] at hQ
          obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
          rw [Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          have hab := (hspec.isNClique Q₀ hQ₀).1 ha hb (fun h => hxy (congrArg k9Emb h))
          have hbound : ∀ i : Fin 9, (k9Emb i).1 < 54 * N ∨
              (base + 54 ≤ (k9Emb i).1 ∧ (k9Emb i).1 < base + 57) := by
            intro i; fin_cases i <;> simp [k9Emb, k9VertMap_def, p, q] <;> omega
          have hloc0 := localPortVerts_lt l₀.2.1 l₀.2.2
          have hloc1 := localPortVerts_lt l₁.2.1 l₁.2.2
          have h0_in : ∀ i : Fin 9, i ∈ k9Port 0 → inLitPort N l₀ (k9Emb i).1 := by
            intro i hi; fin_cases i
            · exact ⟨hp_lt.1, hp_div.1, by simp [k9Emb, k9VertMap_def, p, portVertsNat_def,
                inLocalPort_def,
                Nat.mod_eq_of_lt hloc0.1]⟩
            · exact ⟨hp_lt.2.1, hp_div.2.1, by simp [k9Emb, k9VertMap_def, p, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc0.2.1]⟩
            · exact ⟨hp_lt.2.2, hp_div.2.2, by simp [k9Emb, k9VertMap_def, p, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc0.2.2]⟩
            all_goals exact absurd hi (by decide)
          have h1_in : ∀ i : Fin 9, i ∈ k9Port 1 → inLitPort N l₁ (k9Emb i).1 := by
            intro i hi; fin_cases i
            · exact absurd hi (by decide)
            · exact absurd hi (by decide)
            · exact absurd hi (by decide)
            · exact ⟨hq_lt.1, hq_div.1, by simp [k9Emb, k9VertMap_def, q, portVertsNat_def,
                inLocalPort_def,
                Nat.mod_eq_of_lt hloc1.1]⟩
            · exact ⟨hq_lt.2.1, hq_div.2.1, by simp [k9Emb, k9VertMap_def, q, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc1.2.1]⟩
            · exact ⟨hq_lt.2.2, hq_div.2.2, by simp [k9Emb, k9VertMap_def, q, portVertsNat_def,
              inLocalPort_def,
                Nat.mod_eq_of_lt hloc1.2.2]⟩
            all_goals exact absurd hi (by decide)
          right; refine ⟨l₀, l₁, l₂, hc, hbound a, hbound b, ?_⟩
          by_cases ht0 : a ∈ k9Port 0 ∧ b ∈ k9Port 0
          · left
            have hσ0 : σ l₀.1 = l₀.2.1 := by
              by_contra hne0; exact hab.2.1 ⟨by simp [hne0], ht0.1, ht0.2⟩
            have ma := h0_in a ht0.1; have mb := h0_in b ht0.2
            exact ⟨⟨ma.1, mb.1, ma.2.1, mb.2.1, ma.2.2, mb.2.2⟩, hσ0⟩
          · by_cases ht1 : a ∈ k9Port 1 ∧ b ∈ k9Port 1
            · right; left
              have hσ1 : σ l₁.1 = l₁.2.1 := by
                by_contra hne1; exact hab.2.2.1 ⟨by simp [hne1], ht1.1, ht1.2⟩
              have ma := h1_in a ht1.1; have mb := h1_in b ht1.2
              exact ⟨⟨ma.1, mb.1, ma.2.1, mb.2.1, ma.2.2, mb.2.2⟩, hσ1⟩
            · by_cases ht2 : a ∈ k9Port 2 ∧ b ∈ k9Port 2
              · right; right; left
                have hσ2 : σ l₂.1 = l₂.2.1 := by
                  by_contra hne2; exact hab.2.2.2 ⟨by simp [hne2], ht2.1, ht2.2⟩
                have hmem2 : ∀ i : Fin 9, i ∈ k9Port 2 →
                    (k9Emb i).1 ∈ ({p.1, base + 54, base + 55} : Finset ℕ) := by
                  intro i hi; fin_cases i
                  · simp [k9Emb, k9VertMap_def]
                  · exact absurd hi (by decide)
                  · exact absurd hi (by decide)
                  · exact absurd hi (by decide)
                  · exact absurd hi (by decide)
                  · exact absurd hi (by decide)
                  · simp [k9Emb, k9VertMap_def]
                  · simp [k9Emb, k9VertMap_def]
                  · exact absurd hi (by decide)
                exact ⟨hmem2 a ht2.1, hmem2 b ht2.2, hσ2⟩
              · -- Non-port edge of `K_9`: classify into the remaining 5 disjuncts!
                right; right; right
                by_cases h01 : a ∈ k9Port 0 ∧ b ∈ k9Port 1
                · left; exact ⟨h0_in a h01.1, h1_in b h01.2⟩
                · by_cases h10 : a ∈ k9Port 1 ∧ b ∈ k9Port 0
                  · right; left; exact ⟨h1_in a h10.1, h0_in b h10.2⟩
                  · by_cases h8 : a = 8 ∨ b = 8
                    · right; right; left
                      rcases h8 with rfl | rfl <;> simp [k9VertMap_def]
                    · right; right; right
                      have h5455 := k9_nonport_5455 a b hab.1 ht0 ht1 ht2 h01 h10 h8
                      have h15 : ∀ i : Fin 9, i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 9)) →
                          (k9Emb i).1 ∈ ({p.2.1, p.2.2, q.1, q.2.1, q.2.2} : Finset ℕ) := by
                        intro i hi; fin_cases i
                        · exact absurd hi (by decide)
                        · simp [k9Emb, k9VertMap_def]
                        · simp [k9Emb, k9VertMap_def]
                        · simp [k9Emb, k9VertMap_def]
                        · simp [k9Emb, k9VertMap_def]
                        · simp [k9Emb, k9VertMap_def]
                        all_goals exact absurd hi (by decide)
                      rcases h5455 with ⟨ha67, hb15⟩ | ⟨hb67, ha15⟩
                      · left; exact ⟨by rcases ha67 with rfl | rfl <;> simp [k9VertMap_def],
                          h15 b hb15⟩
                      · right; exact ⟨by rcases hb67 with rfl | rfl <;> simp [k9VertMap_def],
                          h15 a ha15⟩
      · exact ⟨by simp, by simp, by simp⟩

private theorem holyerCompleteFam_cover_var {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool)
    (hσ : ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1)
    (v : ℕ) (hv : v < N) (u w : TorusV) (huw : torusGraph.Adj u w)
    (hnd : isDeletedUnitEdge clauses v (torusToNat u) (torusToNat w) = false) :
    ∃ Q ∈ Finset.univ.biUnion (holyerPieceFam hval σ hσ),
      holyerVarEmb N clauses v hv u ∈ Q ∧ holyerVarEmb N clauses v hv w ∈ Q := by
  classical
  let V := HolyerV N clauses
  let varEmb := holyerVarEmb N clauses
  have hvarEmb_inj : ∀ v hv, Function.Injective (varEmb v hv) := holyerVarEmb_inj N clauses
  let P : Finset (Finset V) := Finset.univ.biUnion (holyerPieceFam hval σ hσ)
  change ∃ Q ∈ P, varEmb v hv u ∈ Q ∧ varEmb v hv w ∈ Q
  by_cases hnp : isTorusPortEdge u w = false
  · obtain ⟨Q₀, hQ₀, hu, hw⟩ := (torusStateFamily_covers (σ v)
      (fun s => !portUsed clauses v (σ v) s)).1 u w huw hnp
    exact ⟨Q₀.image (varEmb v hv), Finset.mem_biUnion.mpr ⟨Sum.inl ⟨v, hv⟩, Finset.mem_univ _,
      Finset.mem_image_of_mem _ hQ₀⟩, Finset.mem_image_of_mem _ hu,
        Finset.mem_image_of_mem _ hw⟩
  · have hpt : isTorusPortEdge u w = true := Bool.eq_true_of_not_eq_false hnp
    simp only [isTorusPortEdge_def, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hpt
    obtain ⟨s, hpol_c⟩ := hpt
    have hex_pol : ∃ pol : Bool, u ∈ torusPortTri pol s ∧ w ∈ torusPortTri pol s := by
      rcases hpol_c with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · exact ⟨true, hu, hw⟩
      · exact ⟨false, hu, hw⟩
    obtain ⟨pol, hu, hw⟩ := hex_pol
    by_cases hpol_eq : pol = σ v
    · subst hpol_eq
      by_cases hused : portUsed clauses v (σ v) s = false
      · have hmem : torusPortTri (σ v) s ∈
            torusStateFamily (σ v) (fun s' => !portUsed clauses v (σ v) s') :=
          (torusStateFamily_covers (σ v) _).2.2.1 s (by simp [hused])
        exact ⟨(torusPortTri (σ v) s).image (varEmb v hv),
          Finset.mem_biUnion.mpr ⟨Sum.inl ⟨v, hv⟩, Finset.mem_univ _,
            Finset.mem_image_of_mem _ hmem⟩,
          Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hw⟩
      · -- Port `(σ v, s)` IS used by some clause `j`!
        have ht_u : portUsed clauses v (σ v) s = true := Bool.eq_true_of_not_eq_false hused
        simp only [portUsed_def, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ht_u
        obtain ⟨c, hc_mem, l, hl_c, ⟨hlv, hlpol⟩, hls⟩ := ht_u
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc_mem
        have hget : clauses.getD j [] = c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hcj
        have hl_eq : l = (v, σ v, s.1) := Prod.ext hlv (Prod.ext hlpol hls)
        subst hl_eq
        have hloc := localPortVerts_eq_torusPortVerts (σ v) s
        let pv := torusPortVerts (σ v) s
        have hpu : u = pv.1 ∨ u = pv.2.1 ∨ u = pv.2.2 := by
          rw [torusPortTri_eq_verts] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
        have hpw : w = pv.1 ∨ w = pv.2.1 ∨ w = pv.2.2 := by
          rw [torusPortTri_eq_verts] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; exact hw
        -- Case split on `clauses.getD j []` (cannot be `[]` or `1`-clause!).
        cases hc_eq : clauses.getD j [] with
        | nil => rw [hget] at hc_eq; rw [hc_eq] at hl_c; simp at hl_c
        | cons l₀ t₁ =>
          cases t₁ with
          | nil =>
            -- 1-clause `[l₀]`: contradicts `hnd`!
            exfalso
            rw [hget] at hc_eq; rw [hc_eq] at hl_c hc_mem
            simp only [List.mem_singleton] at hl_c; subst hl_c
            have hdel : isDeletedUnitEdge clauses v (torusToNat u) (torusToNat w) = true := by
              simp only [isDeletedUnitEdge_def, List.any_eq_true]
              exact ⟨[(v, σ v, s.1)], hc_mem, by
                simp [(inLocalPort_iff (σ v) s u).mpr hu, (inLocalPort_iff (σ v) s w).mpr hw]⟩
            rw [hnd] at hdel; cases hdel
          | cons l₁ t₂ =>
            cases t₂ with
            | nil =>
              -- 2-clause `[l₀, l₁]`: covered by `coreFam ⟨j, hj⟩`!
              have hnot : ¬ (decide (σ l₀.1 ≠ l₀.2.1) = true ∧
                  decide (σ l₁.1 ≠ l₁.2.1) = true) := by
                rintro ⟨h0, h1⟩; simp only [decide_eq_true_eq] at h0 h1
                obtain ⟨l', hl', hval'⟩ := hσ c hc_mem
                rw [← hget, hc_eq] at hl'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
                rcases hl' with rfl | rfl <;> [exact h0 hval'; exact h1 hval']
              have hspec := Classical.choose_spec (k222MinusPorts_partitionable hnot)
              let emb6 : Fin 6 → V := holyerK222Emb N clauses l₀ l₁
                (hval.2.1 _ (hget ▸ hc_mem) l₀ (by rw [hc_eq]; simp)).1
                (hval.2.1 _ (hget ▸ hc_mem) l₁ (by rw [hc_eq]; simp)).1
              have hmem_core : ∀ Q₀ ∈ Classical.choose (k222MinusPorts_partitionable hnot),
                  Q₀.image emb6 ∈ P := fun Q₀ hQ₀ => by
                refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, true), Finset.mem_univ _, ?_⟩
                dsimp only [holyerPieceFam, holyerCoreFam]
                split
                · rename_i a b hab; rw [hc_eq] at hab
                  simp only [List.cons.injEq, and_true] at hab
                  obtain ⟨rfl, rfl⟩ := hab
                  exact Finset.mem_image_of_mem _ hQ₀
                · rename_i a b c' habc; rw [hc_eq] at habc
                  simp only [List.cons.injEq, reduceCtorEq, and_false] at habc
                · rename_i hne2 hne3; exact absurd hc_eq (hne2 l₀ l₁)
              rw [← hget, hc_eq] at hl_c
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_c
              rcases hl_c with rfl | rfl
              · -- `l₀ = (v, σ v, s.1)`
                have hmap : ∀ t : TorusV, t = pv.1 ∨ t = pv.2.1 ∨ t = pv.2.2 →
                    ∃ i ∈ k222Port 0, emb6 i = varEmb v hv t := by
                  intro t ht; rcases ht with rfl | rfl | rfl
                  · exact ⟨0, by decide, Subtype.ext (by
                      simp [emb6, holyerK222Emb, k222VertMap_def, portVertsNat_def,
                        varEmb, holyerVarEmb, hloc, pv])⟩
                  · exact ⟨2, by decide, Subtype.ext (by
                      simp [emb6, holyerK222Emb, k222VertMap_def, portVertsNat_def,
                        varEmb, holyerVarEmb, hloc, pv])⟩
                  · exact ⟨4, by decide, Subtype.ext (by
                      simp [emb6, holyerK222Emb, k222VertMap_def, portVertsNat_def,
                        varEmb, holyerVarEmb, hloc, pv])⟩
                obtain ⟨iu, hiu, heu⟩ := hmap u hpu
                obtain ⟨iw, hiw, hew⟩ := hmap w hpw
                have hne_i : iu ≠ iw :=
                  fun h => huw.ne (hvarEmb_inj v hv (by rw [← heu, ← hew, h]))
                have hadj2 : (k222MinusPorts (decide (σ v ≠ σ v))
                    (decide (σ l₁.1 ≠ l₁.2.1))).Adj iu iw := by
                  refine ⟨hne_i, ?_, by simp, fun ⟨_, ha1, _⟩ => ?_⟩
                  · exact k222Port0_adj hiu hiw hne_i
                  · exact k222Port_disj hiu ha1
                obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := hspec.covers_edges iu iw hadj2
                exact ⟨Q₀.image emb6, hmem_core Q₀ hQ₀,
                  heu ▸ Finset.mem_image_of_mem _ hu0, hew ▸ Finset.mem_image_of_mem _ hw0⟩
              · -- `l₁ = (v, σ v, s.1)`
                have hmap : ∀ t : TorusV, t = pv.1 ∨ t = pv.2.1 ∨ t = pv.2.2 →
                    ∃ i ∈ k222Port 1, emb6 i = varEmb v hv t := by
                  intro t ht; rcases ht with rfl | rfl | rfl
                  · exact ⟨1, by decide, Subtype.ext (by
                      simp [emb6, holyerK222Emb, k222VertMap_def, portVertsNat_def,
                        varEmb, holyerVarEmb, hloc, pv])⟩
                  · exact ⟨3, by decide, Subtype.ext (by
                      simp [emb6, holyerK222Emb, k222VertMap_def, portVertsNat_def,
                        varEmb, holyerVarEmb, hloc, pv])⟩
                  · exact ⟨5, by decide, Subtype.ext (by
                      simp [emb6, holyerK222Emb, k222VertMap_def, portVertsNat_def,
                        varEmb, holyerVarEmb, hloc, pv])⟩
                obtain ⟨iu, hiu, heu⟩ := hmap u hpu
                obtain ⟨iw, hiw, hew⟩ := hmap w hpw
                have hne_i : iu ≠ iw :=
                  fun h => huw.ne (hvarEmb_inj v hv (by rw [← heu, ← hew, h]))
                have hadj2 : (k222MinusPorts (decide (σ l₀.1 ≠ l₀.2.1))
                    (decide (σ v ≠ σ v))).Adj iu iw := by
                  refine ⟨hne_i, ?_, fun ⟨_, ha0, _⟩ => ?_, by simp⟩
                  · exact k222Port1_adj hiu hiw hne_i
                  · exact k222Port_disj ha0 hiu
                obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := hspec.covers_edges iu iw hadj2
                exact ⟨Q₀.image emb6, hmem_core Q₀ hQ₀,
                  heu ▸ Finset.mem_image_of_mem _ hu0, hew ▸ Finset.mem_image_of_mem _ hw0⟩
            | cons l₂ t₃ =>
              cases t₃ with
              | nil =>
                -- 3-clause `[l₀, l₁, l₂]`: `l₀`/`l₁` covered by `coreFam`, `l₂` by `auxFam`!
                let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
                let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
                let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
                let base := 54 * N + 57 * j
                rw [← hget, hc_eq] at hl_c
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_c
                rcases hl_c with rfl | rfl | rfl
                · -- `l₀ = (v, σ v, s.1)`: covered by `K_9` (`k9Port 0`)
                  have hnot : ¬ (decide (σ v ≠ σ v) = true ∧ decide (σ l₁.1 ≠ l₁.2.1) = true ∧
                      decide (σ l₂.1 ≠ l₂.2.1) = true) := by simp
                  have hspec := Classical.choose_spec (k9MinusPorts_partitionable hnot)
                  let k9Emb : Fin 9 → V := fun i =>
                    ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1, by
                      simp only [buildHolyerGraph_def, List.mem_range]
                      have h0 := portVertsNat_lt hv (σ v) (s := s.1)
                      have h1 := portVertsNat_lt (s := l₁.2.2) (hval.2.1 _ (hget ▸ hc_mem) l₁
                        (by rw [hc_eq]; simp)).1 l₁.2.1
                      exact k9VertMap_lt hj h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2⟩
                  have hmem_core : ∀ Q₀ ∈ Classical.choose (k9MinusPorts_partitionable hnot),
                      Q₀.image k9Emb ∈ P := fun Q₀ hQ₀ => by
                    refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, true), Finset.mem_univ _,
                      ?_⟩
                    dsimp only [holyerPieceFam, holyerCoreFam]
                    split
                    · rename_i a b hab; rw [hc_eq] at hab
                      simp only [List.cons.injEq, reduceCtorEq, and_false] at hab
                    · rename_i a b c' habc; rw [hc_eq] at habc
                      simp only [List.cons.injEq, and_true] at habc
                      obtain ⟨rfl, rfl, rfl⟩ := habc
                      exact Finset.mem_image_of_mem _ hQ₀
                    · rename_i hne2 hne3; exact absurd hc_eq (hne3 _ l₁ l₂)
                  have hmap : ∀ t : TorusV, t = pv.1 ∨ t = pv.2.1 ∨ t = pv.2.2 →
                      ∃ i ∈ k9Port 0, k9Emb i = varEmb v hv t := by
                    intro t ht; rcases ht with rfl | rfl | rfl
                    · exact ⟨0, by decide, Subtype.ext (by
                        simp [k9Emb, k9VertMap_def, p, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv])⟩
                    · exact ⟨1, by decide, Subtype.ext (by
                        simp [k9Emb, k9VertMap_def, p, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv])⟩
                    · exact ⟨2, by decide, Subtype.ext (by
                        simp [k9Emb, k9VertMap_def, p, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv])⟩
                  obtain ⟨iu, hiu, heu⟩ := hmap u hpu
                  obtain ⟨iw, hiw, hew⟩ := hmap w hpw
                  have hne_i : iu ≠ iw :=
                    fun h => huw.ne (hvarEmb_inj v hv (by rw [← heu, ← hew, h]))
                  have hadj9 : (k9MinusPorts (decide (σ v ≠ σ v)) (decide (σ l₁.1 ≠ l₁.2.1))
                      (decide (σ l₂.1 ≠ l₂.2.1))).Adj iu iw := by
                    refine ⟨hne_i, by simp, fun ⟨_, ha1, _⟩ => ?_, fun ⟨_, ha2, hb2⟩ => ?_⟩
                    · exact k9Port0_disj1 hiu ha1
                    · exact k9Port0_disj2 hiu hiw ha2 hb2 hne_i
                  obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := hspec.covers_edges iu iw hadj9
                  exact ⟨Q₀.image k9Emb, hmem_core Q₀ hQ₀,
                    heu ▸ Finset.mem_image_of_mem _ hu0, hew ▸ Finset.mem_image_of_mem _ hw0⟩
                · -- `l₁ = (v, σ v, s.1)`: covered by `K_9` (`k9Port 1`)
                  have hnot : ¬ (decide (σ l₀.1 ≠ l₀.2.1) = true ∧ decide (σ v ≠ σ v) = true ∧
                      decide (σ l₂.1 ≠ l₂.2.1) = true) := by simp
                  have hspec := Classical.choose_spec (k9MinusPorts_partitionable hnot)
                  let k9Emb : Fin 9 → V := fun i =>
                    ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1, by
                      simp only [buildHolyerGraph_def, List.mem_range]
                      have h0 := portVertsNat_lt (s := l₀.2.2) (hval.2.1 _ (hget ▸ hc_mem) l₀
                        (by rw [hc_eq]; simp)).1 l₀.2.1
                      have h1 := portVertsNat_lt hv (σ v) (s := s.1)
                      exact k9VertMap_lt hj h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2⟩
                  have hmem_core : ∀ Q₀ ∈ Classical.choose (k9MinusPorts_partitionable hnot),
                      Q₀.image k9Emb ∈ P := fun Q₀ hQ₀ => by
                    refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, true), Finset.mem_univ _,
                      ?_⟩
                    dsimp only [holyerPieceFam, holyerCoreFam]
                    split
                    · rename_i a b hab; rw [hc_eq] at hab
                      simp only [List.cons.injEq, reduceCtorEq, and_false] at hab
                    · rename_i a b c' habc; rw [hc_eq] at habc
                      simp only [List.cons.injEq, and_true] at habc
                      obtain ⟨rfl, rfl, rfl⟩ := habc
                      exact Finset.mem_image_of_mem _ hQ₀
                    · rename_i hne2 hne3; exact absurd hc_eq (hne3 l₀ _ l₂)
                  have hmap : ∀ t : TorusV, t = pv.1 ∨ t = pv.2.1 ∨ t = pv.2.2 →
                      ∃ i ∈ k9Port 1, k9Emb i = varEmb v hv t := by
                    intro t ht; rcases ht with rfl | rfl | rfl
                    · exact ⟨3, by decide, Subtype.ext (by
                        simp [k9Emb, k9VertMap_def, q, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv])⟩
                    · exact ⟨4, by decide, Subtype.ext (by
                        simp [k9Emb, k9VertMap_def, q, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv])⟩
                    · exact ⟨5, by decide, Subtype.ext (by
                        simp [k9Emb, k9VertMap_def, q, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv])⟩
                  obtain ⟨iu, hiu, heu⟩ := hmap u hpu
                  obtain ⟨iw, hiw, hew⟩ := hmap w hpw
                  have hne_i : iu ≠ iw :=
                    fun h => huw.ne (hvarEmb_inj v hv (by rw [← heu, ← hew, h]))
                  have hadj9 : (k9MinusPorts (decide (σ l₀.1 ≠ l₀.2.1)) (decide (σ v ≠ σ v))
                      (decide (σ l₂.1 ≠ l₂.2.1))).Adj iu iw := by
                    refine ⟨hne_i, fun ⟨_, ha0, _⟩ => ?_, by simp, fun ⟨_, ha2, _⟩ => ?_⟩
                    · exact k9Port0_disj1 ha0 hiu
                    · exact k9Port1_disj2 hiu ha2
                  obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := hspec.covers_edges iu iw hadj9
                  exact ⟨Q₀.image k9Emb, hmem_core Q₀ hQ₀,
                    heu ▸ Finset.mem_image_of_mem _ hu0, hew ▸ Finset.mem_image_of_mem _ hw0⟩
                · -- `l₂ = (v, σ v, s.1)`: covered by `T_aux` in `U`-state (`D(0, 3)`)!
                  let auxEmb : TorusV → V := fun t =>
                    ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat t), by
                      simp only [buildHolyerGraph_def, List.mem_range]
                      have h0 := portVertsNat_lt (s := l₀.2.2) (hval.2.1 _ (hget ▸ hc_mem) l₀
                        (by rw [hc_eq]; simp)).1 l₀.2.1
                      have h2 := portVertsNat_lt hv (σ v) (s := s.1)
                      exact auxVertMap_lt hj h0.1 h2.1 h2.2.1 h2.2.2 (torusToNat_lt t)⟩
                  have hmem_aux : ∀ Q₀ ∈ torusStateFamily (!decide (σ v ≠ σ v))
                      (fun s' => decide (s'.1 ≠ 0)), Q₀.image auxEmb ∈ P := fun Q₀ hQ₀ => by
                    refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, false), Finset.mem_univ _,
                      ?_⟩
                    dsimp only [holyerPieceFam, holyerAuxFam]
                    split
                    · rename_i a b c' habc; rw [hc_eq] at habc
                      simp only [List.cons.injEq, and_true] at habc
                      obtain ⟨rfl, rfl, rfl⟩ := habc
                      exact Finset.mem_image_of_mem _ hQ₀
                    · rename_i hne3; exact absurd hc_eq (hne3 l₀ l₁ _)
                  have hmap : ∀ t : TorusV, t = pv.1 ∨ t = pv.2.1 ∨ t = pv.2.2 →
                      ∃ a ∈ torusPortTri false 0, auxEmb a = varEmb v hv t := by
                    intro t ht; rcases ht with rfl | rfl | rfl
                    · exact ⟨(0, 3), by decide, Subtype.ext (by
                        simp [auxEmb, auxVertMap_def, r, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv,
                          torusToNat_def])⟩
                    · exact ⟨(0, 4), by decide, Subtype.ext (by
                        simp [auxEmb, auxVertMap_def, r, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv,
                          torusToNat_def])⟩
                    · exact ⟨(1, 4), by decide, Subtype.ext (by
                        simp [auxEmb, auxVertMap_def, r, portVertsNat_def,
                          varEmb, holyerVarEmb, hloc, pv,
                          torusToNat_def])⟩
                  obtain ⟨au, hau, heu⟩ := hmap u hpu
                  obtain ⟨aw, haw, hew⟩ := hmap w hpw
                  have hne_a : au ≠ aw :=
                    fun h => huw.ne (hvarEmb_inj v hv (by rw [← heu, ← hew, h]))
                  obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := (torusStateFamily_covers (!decide (σ v ≠ σ v))
                    (fun s' => decide (s'.1 ≠ 0))).2.1 0 au (by simpa using hau)
                    aw (by simpa using haw) hne_a
                  exact ⟨Q₀.image auxEmb, hmem_aux Q₀ hQ₀,
                    heu ▸ Finset.mem_image_of_mem _ hu0, hew ▸ Finset.mem_image_of_mem _ hw0⟩
              | cons _ _ =>
                have hlen := (hval.1 c hc_mem).2; rw [← hget, hc_eq] at hlen; simp at hlen
                omega
    · -- Opposite polarity `pol = !(σ v)`: covered by `varFam ⟨v, hv⟩`!
      have hpol_opp : pol = !(σ v) := Bool.eq_not_iff.mpr hpol_eq
      subst hpol_opp
      obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := (torusStateFamily_covers (σ v)
        (fun s' => !portUsed clauses v (σ v) s')).2.1 s u hu w hw huw.ne
      exact ⟨Q₀.image (varEmb v hv), Finset.mem_biUnion.mpr ⟨Sum.inl ⟨v, hv⟩, Finset.mem_univ _,
        Finset.mem_image_of_mem _ hQ₀⟩, Finset.mem_image_of_mem _ hu0,
          Finset.mem_image_of_mem _ hw0⟩

private theorem holyerCompleteFam_cover_clause {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool)
    (hσ : ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1)
    (j : ℕ) (hj : j < clauses.length) (a b : HolyerV N clauses)
    (hab_mem : (a.1, b.1) ∈ clauseGadgetEdges (54 * N + 57 * j) (clauses.getD j [])) :
    ∃ Q ∈ Finset.univ.biUnion (holyerPieceFam hval σ hσ), a ∈ Q ∧ b ∈ Q := by
  classical
  let V := HolyerV N clauses
  let varEmb := holyerVarEmb N clauses
  have hvarEmb_inj : ∀ v (hv : v < N), Function.Injective (varEmb v hv) :=
    holyerVarEmb_inj N clauses
  let varFam := holyerVarFam N clauses σ
  let auxFam := holyerAuxFam hval σ
  let coreFam := holyerCoreFam hval σ hσ
  let pieceFam := holyerPieceFam hval σ hσ
  let P : Finset (Finset V) := Finset.univ.biUnion pieceFam
  have hc_mem : clauses.getD j [] ∈ clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  change ∃ Q ∈ P, a ∈ Q ∧ b ∈ Q
  cases hc_eq : clauses.getD j [] with
  | nil => rw [hc_eq] at hab_mem; simp [clauseGadgetEdges_def] at hab_mem
  | cons l₀ t₁ =>
    cases t₁ with
    | nil => rw [hc_eq] at hab_mem; simp [clauseGadgetEdges_def] at hab_mem
    | cons l₁ t₂ =>
      cases t₂ with
      | nil =>
        -- 2-clause `C_6` edge: covered by `coreFam ⟨j, hj⟩`!
        have hnot : ¬ (decide (σ l₀.1 ≠ l₀.2.1) = true ∧
          decide (σ l₁.1 ≠ l₁.2.1) = true) := by
          rintro ⟨h0, h1⟩; simp only [decide_eq_true_eq] at h0 h1
          obtain ⟨l, hl, hval_l⟩ := hσ _ hc_mem
          rw [hc_eq] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> [exact h0 hval_l; exact h1 hval_l]
        have hspec := Classical.choose_spec (k222MinusPorts_partitionable hnot)
        let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
        let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
        let emb6 : Fin 6 → V := fun i =>
          ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i, by
            simp only [buildHolyerGraph_def, List.mem_range]
            have h0 := portVertsNat_lt (s :=
              l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc_eq]; simp)).1 l₀.2.1
            have h1 := portVertsNat_lt (s :=
              l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc_eq]; simp)).1 l₁.2.1
            fin_cases i <;> simp [k222VertMap_def, p, q] <;> omega⟩
        have hmem_core : ∀ Q₀ ∈ Classical.choose (k222MinusPorts_partitionable hnot),
            Q₀.image emb6 ∈ P := fun Q₀ hQ₀ => by
          refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, true), Finset.mem_univ _, ?_⟩
          dsimp only [pieceFam, holyerPieceFam, coreFam, holyerCoreFam]
          split
          · rename_i x0 x1 hxx; rw [hc_eq] at hxx
            simp only [List.cons.injEq, and_true] at hxx
            obtain ⟨rfl, rfl⟩ := hxx; exact Finset.mem_image_of_mem _ hQ₀
          · rename_i x0 x1 x2 hxx; rw [hc_eq] at hxx
            simp only [List.cons.injEq, reduceCtorEq, and_false] at hxx
          · rename_i hne2 _; exact absurd hc_eq (hne2 l₀ l₁)
        rw [hc_eq] at hab_mem
        simp only [clauseGadgetEdges_def, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hab_mem
        have hex_ij : ∃ i k : Fin 6, (k222MinusPorts true true).Adj i k ∧
            emb6 i = a ∧ emb6 k = b := by
          rcases hab_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨0, 1, by decide, Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact ⟨1, 2, by decide, Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact ⟨2, 3, by decide, Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact ⟨3, 4, by decide, Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact ⟨4, 5, by decide, Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact ⟨5, 0, by decide, Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        obtain ⟨i, k, hik, hei, hek⟩ := hex_ij
        have hik' : (k222MinusPorts (decide (σ l₀.1 ≠ l₀.2.1))
            (decide (σ l₁.1 ≠ l₁.2.1))).Adj i k :=
          ⟨hik.1, hik.2.1, fun ⟨_, hi, hk⟩ => hik.2.2.1 ⟨rfl, hi, hk⟩,
           fun ⟨_, hi, hk⟩ => hik.2.2.2 ⟨rfl, hi, hk⟩⟩
        obtain ⟨Q₀, hQ₀, hi0, hk0⟩ := hspec.covers_edges i k hik'
        exact ⟨Q₀.image emb6, hmem_core Q₀ hQ₀,
          hei ▸ Finset.mem_image_of_mem _ hi0, hek ▸ Finset.mem_image_of_mem _ hk0⟩
      | cons l₂ t₃ =>
        cases t₃ with
        | nil =>
          -- 3-clause `[l₀, l₁, l₂]`: either `T_aux` edge OR `K_9` non-port edge!
          let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
          let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
          let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
          let base := 54 * N + 57 * j
          let auxEmb : TorusV → V := fun t =>
            ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat t), by
              simp only [buildHolyerGraph_def, List.mem_range]
              have h0 := portVertsNat_lt (s :=
                l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc_eq]; simp)).1 l₀.2.1
              have h2 := portVertsNat_lt (s :=
                l₂.2.2) (hval.2.1 _ hc_mem l₂ (by rw [hc_eq]; simp)).1 l₂.2.1
              exact auxVertMap_lt hj h0.1 h2.1 h2.2.1 h2.2.2 (torusToNat_lt t)⟩
          let k9Emb : Fin 9 → V := fun i =>
            ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1, by
              simp only [buildHolyerGraph_def, List.mem_range]
              have h0 := portVertsNat_lt (s :=
                l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc_eq]; simp)).1 l₀.2.1
              have h1 := portVertsNat_lt (s :=
                l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc_eq]; simp)).1 l₁.2.1
              exact k9VertMap_lt hj h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2⟩
          have hnot : ¬ (decide (σ l₀.1 ≠ l₀.2.1) = true ∧
              decide (σ l₁.1 ≠ l₁.2.1) = true ∧ decide (σ l₂.1 ≠ l₂.2.1) = true) := by
            rintro ⟨h0, h1, h2⟩; simp only [decide_eq_true_eq] at h0 h1 h2
            obtain ⟨l, hl, hval_l⟩ := hσ _ hc_mem
            rw [hc_eq] at hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact h0 hval_l
            · exact h1 hval_l
            · exact h2 hval_l
          have hspec := Classical.choose_spec (k9MinusPorts_partitionable hnot)
          have hmem_aux : ∀ Q₀ ∈ torusStateFamily (!decide (σ l₂.1 ≠ l₂.2.1))
              (fun s' => decide (s'.1 ≠ 0)), Q₀.image auxEmb ∈ P := fun Q₀ hQ₀ => by
            refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, false), Finset.mem_univ _, ?_⟩
            dsimp only [pieceFam, holyerPieceFam, auxFam, holyerAuxFam]
            split
            · rename_i x0 x1 x2 hxx; rw [hc_eq] at hxx
              simp only [List.cons.injEq, and_true] at hxx
              obtain ⟨rfl, rfl, rfl⟩ := hxx; exact Finset.mem_image_of_mem _ hQ₀
            · rename_i hne3; exact absurd hc_eq (hne3 l₀ l₁ l₂)
          have hmem_core : ∀ Q₀ ∈ Classical.choose (k9MinusPorts_partitionable hnot),
              Q₀.image k9Emb ∈ P := fun Q₀ hQ₀ => by
            refine Finset.mem_biUnion.mpr ⟨Sum.inr (⟨j, hj⟩, true), Finset.mem_univ _, ?_⟩
            dsimp only [pieceFam, holyerPieceFam, coreFam, holyerCoreFam]
            split
            · rename_i x0 x1 hxx; rw [hc_eq] at hxx
              simp only [List.cons.injEq, reduceCtorEq, and_false] at hxx
            · rename_i x0 x1 x2 hxx; rw [hc_eq] at hxx
              simp only [List.cons.injEq, and_true] at hxx
              obtain ⟨rfl, rfl, rfl⟩ := hxx; exact Finset.mem_image_of_mem _ hQ₀
            · rename_i _ hne3; exact absurd hc_eq (hne3 l₀ l₁ l₂)
          rw [hc_eq] at hab_mem
          simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map,
            Prod.mk.injEq] at hab_mem
          rcases hab_mem with ⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩
          · -- `T_aux` edge `(i, k)`!
            have hlt := (mem_torusEdgePairs_iff i k).mp hik
            let u := natToTorus i hlt.1
            let w := natToTorus k hlt.2.1
            have huw : torusGraph.Adj u w := hlt.2.2.2
            have hea : auxEmb u = a := Subtype.ext (by
              dsimp [auxEmb, u]; rw [torusToNat_natToTorus]; exact h1)
            have heb : auxEmb w = b := Subtype.ext (by
              dsimp [auxEmb, w]; rw [torusToNat_natToTorus]; exact h2)
            by_cases hnp : isTorusPortEdge u w = false
            · obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := (torusStateFamily_covers
                (!decide (σ l₂.1 ≠ l₂.2.1)) (fun s' => decide (s'.1 ≠ 0))).1 u w huw hnp
              exact ⟨Q₀.image auxEmb, hmem_aux Q₀ hQ₀,
                hea ▸ Finset.mem_image_of_mem _ hu0, heb ▸ Finset.mem_image_of_mem _ hw0⟩
            · have hpt : isTorusPortEdge u w = true := Bool.eq_true_of_not_eq_false hnp
              simp only [isTorusPortEdge_def, List.any_eq_true, List.mem_finRange, true_and,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpt
              obtain ⟨s, hpol_c⟩ := hpt
              have hex_pol : ∃ pol : Bool, u ∈ torusPortTri pol s ∧
                w ∈ torusPortTri pol s := by
                rcases hpol_c with ⟨hu, hw⟩ | ⟨hu, hw⟩
                · exact ⟨true, hu, hw⟩
                · exact ⟨false, hu, hw⟩
              obtain ⟨pol, hu, hw⟩ := hex_pol
              by_cases hpol_eq : pol = !decide (σ l₂.1 ≠ l₂.2.1)
              · by_cases hs0 : s.1 ≠ 0
                · have hmem := (torusStateFamily_covers (!decide (σ l₂.1 ≠ l₂.2.1))
                    (fun s' => decide (s'.1 ≠ 0))).2.2.1 s (by simp [hs0])
                  exact ⟨(torusPortTri (!decide (σ l₂.1 ≠ l₂.2.1)) s).image auxEmb,
                    hmem_aux _ hmem,
                    hea ▸ Finset.mem_image_of_mem _ (hpol_eq ▸ hu),
                    heb ▸ Finset.mem_image_of_mem _ (hpol_eq ▸ hw)⟩
                · have hs_zero : s = 0 := Fin.ext (by omega)
                  subst hs_zero
                  cases hpol_v : pol
                  · -- `pol = false` = `D(0,3)` = `l₂`'s port, and `σ l₂.1 ≠ l₂.2.1`!
                    -- Covered by `varFam ⟨l₂.1, _⟩` (opposite-polarity port of `T_{l₂.1}`)!
                    have hfalse2 : σ l₂.1 ≠ l₂.2.1 := by
                      rw [hpol_v] at hpol_eq
                      by_contra h; simp [h] at hpol_eq
                    have hl2 := hval.2.1 _ hc_mem l₂ (by rw [hc_eq]; simp)
                    have hloc2 := localPortVerts_eq_torusPortVerts l₂.2.1 ⟨l₂.2.2, hl2.2⟩
                    let pv2 := torusPortVerts l₂.2.1 ⟨l₂.2.2, hl2.2⟩
                    have hmap_r : ∀ t : TorusV, t ∈ torusPortTri false 0 →
                        ∃ t' ∈ torusPortTri l₂.2.1 ⟨l₂.2.2, hl2.2⟩,
                          varEmb l₂.1 hl2.1 t' = auxEmb t := by
                      intro t ht
                      have ht3 : torusToNat t = 3 ∨ torusToNat t = 4 ∨ torusToNat t = 10 := by
                        revert t ht; decide
                      rcases ht3 with h | h | h
                      · exact ⟨pv2.1, by rw [torusPortTri_eq_verts]; simp [pv2],
                        Subtype.ext (by
                          simp [varEmb, holyerVarEmb, auxEmb, auxVertMap_def, r, portVertsNat_def,
                            hloc2, pv2, h])⟩
                      · exact ⟨pv2.2.1, by rw [torusPortTri_eq_verts]; simp [pv2],
                        Subtype.ext (by
                          simp [varEmb, holyerVarEmb, auxEmb, auxVertMap_def, r, portVertsNat_def,
                            hloc2, pv2, h])⟩
                      · exact ⟨pv2.2.2, by rw [torusPortTri_eq_verts]; simp [pv2],
                        Subtype.ext (by
                          simp [varEmb, holyerVarEmb, auxEmb, auxVertMap_def, r, portVertsNat_def,
                            hloc2, pv2, h])⟩
                    obtain ⟨u', hu', heu'⟩ := hmap_r u (hpol_v ▸ hu)
                    obtain ⟨w', hw', hew'⟩ := hmap_r w (hpol_v ▸ hw)
                    have hne' : u' ≠ w' := fun h => by
                      have := hvarEmb_inj l₂.1 hl2.1
                      have heq_ab : a = b := by rw [← hea, ← heb, ← heu', ← hew', h]
                      exact huw.ne (by
                        have hlt1 := hlt.2.2.1
                        have ha_val : auxVertMap p.1 r.1 r.2.1 r.2.2 base i =
                            auxVertMap p.1 r.1 r.2.1 r.2.2 base k :=
                              h1.trans ((congrArg Subtype.val heq_ab).trans h2.symm)
                        have hp_lt := portVertsNat_lt (s :=
                          l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc_eq]; simp)).1 l₀.2.1
                        have hr_lt := portVertsNat_lt (s := l₂.2.2) hl2.1 l₂.2.1
                        have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
                        have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
                        have hr_nd := localPortVerts_nodup l₂.2.1 l₂.2.2
                        have hv02 : l₀.1 ≠ l₂.1 := by
                          have hnd := hval.2.2.1 _ hc_mem
                          rw [hc_eq] at hnd
                          simp only [List.map_cons, List.map_nil, List.nodup_cons,
                            List.mem_cons, List.not_mem_nil, or_false, not_or,
                            List.nodup_nil, and_true] at hnd
                          exact hnd.1.2
                        have hik_eq := auxVertMap_inj hp_lt.1 hr_lt.1 hr_lt.2.1 hr_lt.2.2
                          (by intro he; exact hv02 (by omega))
                            (by intro he; exact hv02 (by omega))
                          (by intro he; exact hv02 (by omega))
                          (by dsimp [r, portVertsNat_def]; omega)
                          (by dsimp [r, portVertsNat_def]; omega)
                          (by dsimp [r, portVertsNat_def]; omega) hlt.1 hlt.2.1 ha_val
                        omega)
                    have hpol_opp : l₂.2.1 = !(σ l₂.1) := Bool.eq_not_iff.mpr hfalse2.symm
                    obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := (torusStateFamily_covers (σ l₂.1)
                      (fun s' => !portUsed clauses l₂.1 (σ l₂.1) s')).2.1 ⟨l₂.2.2, hl2.2⟩
                      u' (hpol_opp ▸ hu') w' (hpol_opp ▸ hw') hne'
                    exact ⟨Q₀.image (varEmb l₂.1 hl2.1),
                      Finset.mem_biUnion.mpr ⟨Sum.inl ⟨l₂.1, hl2.1⟩, Finset.mem_univ _,
                        Finset.mem_image_of_mem _ hQ₀⟩,
                      hea ▸ heu' ▸ Finset.mem_image_of_mem _ hu0,
                      heb ▸ hew' ▸ Finset.mem_image_of_mem _ hw0⟩
                  · -- `pol = true` = `U(0,0)` = `t₂` of `K_9`, and `σ l₂.1 = l₂.2.1`!
                    -- Covered by `K_9` (`k9Port 2`)!
                    have htrue2 : σ l₂.1 = l₂.2.1 := by
                      rw [hpol_v] at hpol_eq
                      by_contra h; simp [h] at hpol_eq
                    have hmap_k9 : ∀ t : TorusV, t ∈ torusPortTri true 0 →
                        ∃ i' ∈ k9Port 2, k9Emb i' = auxEmb t := by
                      intro t ht
                      have ht3 : torusToNat t = 0 ∨ torusToNat t = 6 ∨ torusToNat t = 7 := by
                        revert t ht; decide
                      rcases ht3 with h | h | h
                      · exact ⟨0, by decide, Subtype.ext (by simp [k9Emb, k9VertMap_def, auxEmb,
                        auxVertMap_def, h])⟩
                      · exact ⟨6, by decide, Subtype.ext (by simp [k9Emb, k9VertMap_def, auxEmb,
                        auxVertMap_def, h])⟩
                      · exact ⟨7, by decide, Subtype.ext (by simp [k9Emb, k9VertMap_def, auxEmb,
                        auxVertMap_def, h])⟩
                    obtain ⟨iu, hiu, heu⟩ := hmap_k9 u (hpol_v ▸ hu)
                    obtain ⟨iw, hiw, hew⟩ := hmap_k9 w (hpol_v ▸ hw)
                    have hne_i : iu ≠ iw := fun h => by
                      have heq_t : torusToNat u = torusToNat w := by
                        have hlt1 := hlt.2.2.1
                        have ha_val : auxVertMap p.1 r.1 r.2.1 r.2.2 base i =
                            auxVertMap p.1 r.1 r.2.1 r.2.2 base k := by
                          have : auxEmb u = auxEmb w := by rw [← heu, ← hew, h]
                          have := congrArg Subtype.val this
                          dsimp [auxEmb, u, w] at this
                          rwa [torusToNat_natToTorus, torusToNat_natToTorus] at this
                        have hp_lt := portVertsNat_lt (s :=
                          l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc_eq]; simp)).1 l₀.2.1
                        have hr_lt := portVertsNat_lt (s :=
                          l₂.2.2) (hval.2.1 _ hc_mem l₂ (by rw [hc_eq]; simp)).1 l₂.2.1
                        have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
                        have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
                        have hr_nd := localPortVerts_nodup l₂.2.1 l₂.2.2
                        have hv02 : l₀.1 ≠ l₂.1 := by
                          have hnd := hval.2.2.1 _ hc_mem
                          rw [hc_eq] at hnd
                          simp only [List.map_cons, List.map_nil, List.nodup_cons,
                            List.mem_cons, List.not_mem_nil, or_false, not_or,
                            List.nodup_nil, and_true] at hnd
                          exact hnd.1.2
                        have hik_eq := auxVertMap_inj hp_lt.1 hr_lt.1 hr_lt.2.1 hr_lt.2.2
                          (by intro he; exact hv02 (by omega))
                            (by intro he; exact hv02 (by omega))
                          (by intro he; exact hv02 (by omega))
                          (by dsimp [r, portVertsNat_def]; omega)
                          (by dsimp [r, portVertsNat_def]; omega)
                          (by dsimp [r, portVertsNat_def]; omega) hlt.1 hlt.2.1 ha_val
                        omega
                      exact huw.ne (torusToNat_injective heq_t)
                    have hadj9 : (k9MinusPorts (decide (σ l₀.1 ≠ l₀.2.1))
                        (decide (σ l₁.1 ≠ l₁.2.1)) (decide (σ l₂.1 ≠ l₂.2.1))).Adj iu iw := by
                      refine ⟨hne_i, fun ⟨_, ha0, hb0⟩ => ?_, fun ⟨_, ha1, _⟩ => ?_,
                        by simp [htrue2]⟩
                      · exact k9Port0_disj2 ha0 hb0 hiu hiw hne_i
                      · exact k9Port1_disj2 ha1 hiu
                    obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := hspec.covers_edges iu iw hadj9
                    exact ⟨Q₀.image k9Emb, hmem_core Q₀ hQ₀,
                      hea ▸ heu ▸ Finset.mem_image_of_mem _ hu0,
                      heb ▸ hew ▸ Finset.mem_image_of_mem _ hw0⟩
              · -- Opposite-polarity port of `T_aux`: covered by `auxFam`!
                have hpol_opp : pol = !(!decide (σ l₂.1 ≠ l₂.2.1)) :=
                  Bool.eq_not_iff.mpr hpol_eq
                obtain ⟨Q₀, hQ₀, hu0, hw0⟩ := (torusStateFamily_covers
                  (!decide (σ l₂.1 ≠ l₂.2.1)) (fun s' => decide (s'.1 ≠ 0))).2.1 s
                  u (hpol_opp ▸ hu) w (hpol_opp ▸ hw) huw.ne
                exact ⟨Q₀.image auxEmb, hmem_aux Q₀ hQ₀,
                  hea ▸ Finset.mem_image_of_mem _ hu0, heb ▸ Finset.mem_image_of_mem _ hw0⟩
          · -- `K_9` non-port edge `(i, k)`: covered by `coreFam ⟨j, hj⟩`!
            have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
            have hik' : (k9MinusPorts (decide (σ l₀.1 ≠ l₀.2.1))
                (decide (σ l₁.1 ≠ l₁.2.1)) (decide (σ l₂.1 ≠ l₂.2.1))).Adj
                ⟨i, hlt.1⟩ ⟨k, hlt.2.1⟩ :=
              ⟨hlt.2.2.2.1,
               fun ⟨_, ha, hb⟩ => hlt.2.2.2.2.1 ⟨rfl, ha, hb⟩,
               fun ⟨_, ha, hb⟩ => hlt.2.2.2.2.2.1 ⟨rfl, ha, hb⟩,
               fun ⟨_, ha, hb⟩ => hlt.2.2.2.2.2.2 ⟨rfl, ha, hb⟩⟩
            obtain ⟨Q₀, hQ₀, hi0, hk0⟩ := hspec.covers_edges ⟨i, hlt.1⟩ ⟨k, hlt.2.1⟩ hik'
            exact ⟨Q₀.image k9Emb, hmem_core Q₀ hQ₀,
              (Subtype.ext h1 : k9Emb ⟨i, hlt.1⟩ = a) ▸ Finset.mem_image_of_mem _ hi0,
              (Subtype.ext h2 : k9Emb ⟨k, hlt.2.1⟩ = b) ▸ Finset.mem_image_of_mem _ hk0⟩
        | cons _ _ =>
          have hlen := (hval.1 _ hc_mem).2; rw [hc_eq] at hlen; simp at hlen; omega

/-- **Completeness (`←`)**: Given a satisfying assignment `σ` for a valid annotated formula,
`buildHolyerGraph N clauses` admits an explicit `K_3`-edge partition. -/
theorem holyer_complete {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses)
    (hsat : ∃ σ : ℕ → Bool, ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1) :
    buildHolyerGraph N clauses ∈ TriangleEdgePartition := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let pieceFam := holyerPieceFam hval σ hσ
  let P := Finset.univ.biUnion pieceFam
  refine ⟨P, ?_, ?_, ?_⟩
  · intro Q hQ
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and] at hQ
    obtain ⟨α, hQα⟩ := hQ
    exact (holyerPieceFam_valid hval σ hσ α).1 Q hQα
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and] at hQ₁ hQ₂
    obtain ⟨α₁, hQ₁α⟩ := hQ₁; obtain ⟨α₂, hQ₂α⟩ := hQ₂
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q₁ ∩ Q₂).card)
    rw [Finset.mem_inter] at hx hy
    have h1 := (holyerPieceFam_valid hval σ hσ α₁).2.2 Q₁ hQ₁α x hx.1 y hy.1 hxy
    have h2 := (holyerPieceFam_valid hval σ hσ α₂).2.2 Q₂ hQ₂α x hx.2 y hy.2 hxy
    have hα : α₁ = α₂ := holyer_owns_unique hval σ (fun h => hxy (Subtype.ext h)) h1 h2
    subst hα
    have hle := (holyerPieceFam_valid hval σ hσ α₁).2.1 Q₁ hQ₁α Q₂ hQ₂α hne
    omega
  · intro x y hxy
    rcases holyer_adj_cases hxy with ⟨v, hv, i, k, hik, hnd, hor⟩ | ⟨j, hj, he⟩
    · have hlt := (mem_torusEdgePairs_iff i k).mp hik
      rcases hor with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · have hxe : holyerVarEmb N clauses v hv (natToTorus i hlt.1) = x :=
          Subtype.ext (by dsimp [holyerVarEmb]; rw [torusToNat_natToTorus]; omega)
        have hye : holyerVarEmb N clauses v hv (natToTorus k hlt.2.1) = y :=
          Subtype.ext (by dsimp [holyerVarEmb]; rw [torusToNat_natToTorus]; omega)
        obtain ⟨Q, hQP, hxQ, hyQ⟩ := holyerCompleteFam_cover_var hval σ hσ v hv _ _ hlt.2.2.2 (by
          rw [torusToNat_natToTorus, torusToNat_natToTorus]; exact hnd)
        exact ⟨Q, hQP, hxe ▸ hxQ, hye ▸ hyQ⟩
      · have hye : holyerVarEmb N clauses v hv (natToTorus i hlt.1) = y :=
          Subtype.ext (by dsimp [holyerVarEmb]; rw [torusToNat_natToTorus]; omega)
        have hxe : holyerVarEmb N clauses v hv (natToTorus k hlt.2.1) = x :=
          Subtype.ext (by dsimp [holyerVarEmb]; rw [torusToNat_natToTorus]; omega)
        obtain ⟨Q, hQP, hyQ, hxQ⟩ := holyerCompleteFam_cover_var hval σ hσ v hv _ _ hlt.2.2.2 (by
          rw [torusToNat_natToTorus, torusToNat_natToTorus]; exact hnd)
        exact ⟨Q, hQP, hxe ▸ hxQ, hye ▸ hyQ⟩
    · rcases he with h | h
      · exact holyerCompleteFam_cover_clause hval σ hσ j hj x y h
      · obtain ⟨Q, hQP, hyQ, hxQ⟩ := holyerCompleteFam_cover_clause hval σ hσ j hj y x h
        exact ⟨Q, hQP, hxQ, hyQ⟩


/-- **Main Combinatorial Correctness of Holyer's Reduction**:
`threeSATThreeToK3EdgePart φ ∈ TriangleEdgePartition ↔ φ ∈ ThreeSATThree`. -/
theorem mem_triangleEdgePartition_threeSATThreeToK3EdgePart_iff (φ : CNF ℕ) :
    threeSATThreeToK3EdgePart φ ∈ TriangleEdgePartition ↔ φ ∈ ThreeSATThree := by
  rw [threeSATThreeToK3EdgePart_def]
  dsimp only
  by_cases hg : isThreeSATThreeGuard φ = true
  · simp only [hg, Bool.not_true, Bool.false_or]
    by_cases hemp : (simplifyCNF φ).any List.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      constructor
      · intro h; exact absurd h graphK2_notMem_triangleEdgePartition
      · rintro ⟨_, _, hsat⟩
        obtain ⟨σ, hσ⟩ := (annotated_sat_iff hg).mpr hsat
        rw [List.any_eq_true] at hemp
        obtain ⟨c, hc, hc_emp⟩ := hemp
        have hc_nil : c = [] := List.isEmpty_iff.mp hc_emp
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        have hmem : ([] : List (ℕ × Bool × ℕ)) ∈ annotateCNF (simplifyCNF φ) := by
          simp only [annotateCNF_def, List.mem_map, List.mem_range]
          refine ⟨j, hj, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          simp [hcj, hc_nil]
        obtain ⟨l, hl, _⟩ := hσ [] hmem
        simp at hl
    · have hne : (simplifyCNF φ).any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hval := isValidAnnotated_of_guard hg hne
      have hg' := hg
      simp only [isThreeSATThreeGuard_def, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq] at hg'
      have hocc : ∀ v, φ.vars.count v ≤ 3 := fun v => by
        by_cases hv : v ∈ φ.vars
        · exact hg'.2 v hv
        · rw [List.count_eq_zero.mpr hv]; omega
      constructor
      · intro hpart
        exact ⟨hg'.1, hocc, (annotated_sat_iff hg).mp (holyer_sound hval hpart)⟩
      · rintro ⟨_, _, hsat⟩
        exact holyer_complete hval ((annotated_sat_iff hg).mpr hsat)
  · have hgf : isThreeSATThreeGuard φ = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.not_false, Bool.true_or, ↓reduceIte]
    constructor
    · intro h; exact absurd h graphK2_notMem_triangleEdgePartition
    · rintro ⟨hw, hocc, _⟩
      exfalso; apply hg
      simp only [isThreeSATThreeGuard_def, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨hw, fun v _ => hocc v⟩

end Papers.arxiv_2404_10023
