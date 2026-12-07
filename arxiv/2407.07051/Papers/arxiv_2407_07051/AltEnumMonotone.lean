module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.AltEnumMonotonePrimePower
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Enumerator Bounds for Monotone Graph Properties (Section 4.2)

This module extends Lemma 4.11 (`AltEnumMonotonePrimePower`) to all `k ≥ 1`:

* **Theorem 4.7 (`thm:alternating-enumerator-monotone`)**: Every monotone non-`k`-trivial graph
  property over `ZMod p` has a nonzero alternating enumerator on a graph containing `K_{ℓ, ℓ}`
  with `ℓ > k / p^2` (and `ℓ > k / 4` in characteristic `0`).
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph Cslib.BitString
open scoped BigOperators

section MonotoneProperties

/-- Extend a `(k - 1)`-vertex graph to a `k`-vertex graph by adding a universal vertex (index
`Fin.last (k - 1)`). -/
private def addUniversalVertex {k : ℕ} (G : SimpleGraph (Fin k)) : SimpleGraph (Fin (k + 1)) where
  Adj u v :=
    u ≠ v ∧ (u = Fin.last k ∨ v = Fin.last k ∨
      ∃ (hu : u.1 < k) (hv : v.1 < k), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩)
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with rfl | rfl | ⟨hu, hv, hadj⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hv, hu, hadj.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Extend a `(k - 1)`-vertex graph to a `k`-vertex graph by adding an isolated vertex (index
`Fin.last (k - 1)`). -/
private def addIsolatedVertex {k : ℕ} (G : SimpleGraph (Fin k)) : SimpleGraph (Fin (k + 1)) where
  Adj u v := ∃ (hu : u.1 < k) (hv : v.1 < k), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  symm := ⟨by rintro u v ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨by rintro u ⟨hu, _, h⟩; exact G.loopless.irrefl _ h⟩

/-- Induction core for Theorem 4.7: for `p^ℓ ≤ k` (`ℓ ≥ 1`), every monotone non-`k`-trivial
property `Φ` over `ZMod p` has a `k`-vertex graph `H` with `Φ↓(H) ≠ 0` and
`K_{p^(ℓ-1), p^(ℓ-1)} ⊆ H`. -/
private theorem alternating_enumerator_monotone_aux {p ℓ : ℕ} [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ) :
    ∀ d : ℕ, ∀ (Φ : GraphInvariant (ZMod p)),
      Φ.IsGraphProperty → Φ.IsMonotonePropOn (p ^ ℓ + d) → ¬Φ.IsKTrivial (p ^ ℓ + d) →
      ∃ H : SimpleGraph (Fin (p ^ ℓ + d)),
        Φ.altEnum H ≠ 0 ∧
          HasSubgraphCopy (completeBipartiteGraph (p ^ (ℓ - 1)) (p ^ (ℓ - 1))) H := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  intro d
  induction d with
  | zero =>
    intro Φ hprop hmono hnt
    exact alternating_enumerator_monotone_prime_power hℓ Φ hprop hmono hnt
  | succ d ih =>
    intro Φ hprop hmono hnt
    set k : ℕ := p ^ ℓ + d
    have hprop' := GraphInvariant.isGraphProperty_iff.mp hprop
    have hmono' : ∀ G H : SimpleGraph (Fin (k + 1)),
        H ≤ G → Φ.toFun (k + 1) G = 1 → Φ.toFun (k + 1) H = 1 :=
      GraphInvariant.isMonotonePropOn_iff.mp hmono
    obtain ⟨hbot, htop⟩ := monotone_bot_one_top_zero hprop hmono hnt
    change Φ.toFun (k + 1) ⊥ = 1 at hbot
    change Φ.toFun (k + 1) ⊤ = 0 at htop
    let starGraph : SimpleGraph (Fin (k + 1)) := addUniversalVertex (⊥ : SimpleGraph (Fin k))
    let cliqueIsoGraph : SimpleGraph (Fin (k + 1)) := addIsolatedVertex (⊤ : SimpleGraph (Fin k))
    -- Helper: lift a `k`-vertex graph `H'` to `k + 1` vertices via `Fin.castSucc`.
    let castEmb : EdgeIdx k ↪ EdgeIdx (k + 1) :=
      { toFun := fun ⟨e, he⟩ =>
          ⟨Sym2.map Fin.castSucc e, by
            induction e using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
              simpa [Sym2.mk_isDiag_iff] using Fin.castSucc_injective k |>.ne huv⟩
        inj' := fun ⟨e₁, _⟩ ⟨e₂, _⟩ h => Subtype.ext (Sym2.map.injective (Fin.castSucc_injective k)
          (congrArg Subtype.val h)) }
    let Jold : Finset (EdgeIdx (k + 1)) := Finset.univ.map castEmb
    have hJold_iff (ed : EdgeIdx (k + 1)) :
        ed ∈ Jold ↔ Fin.last k ∉ ed.1 := by
      rcases ed with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ u v =>
        simp only [Jold, Finset.mem_map, Finset.mem_univ, true_and, castEmb,
          Sym2.mem_iff, not_or]
        constructor
        · rintro ⟨⟨a, _⟩, ha⟩
          induction a using Sym2.ind with
          | _ x y =>
            have hab : s(x.castSucc, y.castSucc) = s(u, v) := congrArg Subtype.val ha
            rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(Fin.castSucc_ne_last x).symm, (Fin.castSucc_ne_last y).symm⟩
            · exact ⟨(Fin.castSucc_ne_last y).symm, (Fin.castSucc_ne_last x).symm⟩
        · rintro ⟨hu, hv⟩
          have hu' : u.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.2)
            (fun h => hu (Fin.ext h.symm))
          have hv' : v.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2)
            (fun h => hv (Fin.ext h.symm))
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he'
          refine ⟨⟨s(⟨u.1, hu'⟩, ⟨v.1, hv'⟩), ?_⟩, Subtype.ext ?_⟩
          · rw [Sym2.mk_isDiag_iff]
            intro hEq
            exact huv (Fin.ext (by simpa using congrArg Fin.val hEq))
          · simp [Fin.castSucc]
    -- Case 1: `Φ(K_{1, k}) = 1` (adding a universal vertex).
    by_cases hcase1 : Φ.toFun (k + 1) starGraph = 1
    · let Ψ : GraphInvariant (ZMod p) :=
        { toFun := fun m G =>
            if hm : m = k then Φ.toFun (k +
              1) (addUniversalVertex (G.map (finCongr hm).toEmbedding))
            else 0
          map_iso := fun {m} {G₁} {G₂} ⟨iso⟩ => by
            split_ifs with hm
            · subst hm
              refine Φ.map_iso ⟨{
                toEquiv :=
                  { toFun := fun u =>
                      if hu : u.1 < k then (iso ⟨u.1, hu⟩).castSucc else Fin.last k
                    invFun := fun u =>
                      if hu : u.1 < k then (iso.symm ⟨u.1, hu⟩).castSucc else Fin.last k
                    left_inv := fun u => by
                      by_cases hu : u.1 < k
                      · simp [hu, Fin.castSucc]
                      · have hlast : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                        simp [hlast]
                    right_inv := fun u => by
                      by_cases hu : u.1 < k
                      · simp [hu, Fin.castSucc]
                      · have hlast : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                        simp [hlast] }
                map_rel_iff' := by
                  intro u v
                  dsimp only [addUniversalVertex, Equiv.coe_fn_mk]
                  by_cases hu : u.1 < k <;> by_cases hv : v.1 < k
                  · simp only [hu, hv, ↓reduceDIte, Fin.castSucc_ne_last,
                      false_or, Fin.val_castSucc, Fin.is_lt, exists_true_left]
                    have hun : u ≠ Fin.last k := fun h => by subst h; simp at hu
                    have hvn : v ≠ Fin.last k := fun h => by subst h; simp at hv
                    simp only [hun, hvn, false_or]
                    constructor
                    · rintro ⟨_, h⟩
                      have h' : (G₂.map (finCongr rfl).toEmbedding).Adj (iso ⟨u.1, hu⟩)
                          (iso ⟨v.1, hv⟩) := h
                      have h'' : G₂.Adj (iso ⟨u.1, hu⟩) (iso ⟨v.1, hv⟩) := by
                        simpa using h'
                      have h1 := iso.map_rel_iff.mp h''
                      exact ⟨fun hEq => h1.ne (Fin.ext (by simpa using congrArg Fin.val hEq)),
                        by simpa using h1⟩
                    · rintro ⟨_, h⟩
                      have h1 : G₁.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by simpa using h
                      have h2 := iso.map_rel_iff.mpr h1
                      exact ⟨(Fin.castSucc_injective k).ne (iso.injective.ne h1.ne),
                        by simpa using h2⟩
                  · have hvlast : v = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                    subst hvlast
                    simp [hu, Fin.castSucc_ne_last,
                      show u ≠ Fin.last k from fun h => by subst h; simp at hu]
                  · have hulast : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                    subst hulast
                    simp [hv, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm,
                      show Fin.last k ≠ v from fun h => by subst h; simp at hv]
                  · have hulast : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                    have hvlast : v = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                    subst hulast; subst hvlast
                    simp }⟩
            · rfl }
      have hΨ_eval (G : SimpleGraph (Fin k)) : Ψ.toFun k G =
        Φ.toFun (k + 1) (addUniversalVertex G) := by
        simp only [Ψ, ↓reduceDIte]
        have heq : G.map (finCongr rfl).toEmbedding = G := by
          ext u v; simp
        rw [heq]
      have hΨ_prop : Ψ.IsGraphProperty := by
        rw [GraphInvariant.isGraphProperty_iff]
        intro m G
        by_cases hm : m = k
        · subst hm; rw [hΨ_eval]; exact hprop' (k + 1) _
        · left; simp [Ψ, hm]
      have hΨ_mono : Ψ.IsMonotonePropOn k := by
        rw [GraphInvariant.isMonotonePropOn_iff]
        intro G₁ G₂ hle h1
        rw [hΨ_eval] at h1 ⊢
        refine hmono' (addUniversalVertex G₁) (addUniversalVertex G₂) ?_ h1
        rintro u v ⟨hne, h⟩
        refine ⟨hne, ?_⟩
        rcases h with h | h | ⟨hu, hv, hadj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hu, hv, hle hadj⟩)
      have hΨ_nt : ¬Ψ.IsKTrivial k := by
        rw [GraphInvariant.not_isKTrivial_iff]
        refine ⟨⊥, ⊤, ?_⟩
        rw [hΨ_eval, hΨ_eval]
        have htop_eq : addUniversalVertex (⊤ : SimpleGraph (Fin k)) = ⊤ := by
          ext u v
          simp only [addUniversalVertex, top_adj, and_iff_left_iff_imp]
          intro hne
          by_cases hu : u.1 < k
          · by_cases hv : v.1 < k
            · exact Or.inr (Or.inr ⟨hu, hv,
              fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))⟩)
            · exact Or.inr (Or.inl (Fin.ext (by simp [Fin.last]; omega)))
          · exact Or.inl (Fin.ext (by simp [Fin.last]; omega))
        rw [htop_eq, htop]
        change Φ.toFun (k + 1) starGraph ≠ 0
        rw [hcase1]; exact one_ne_zero
      obtain ⟨H', hH'ne, hH'sub⟩ := ih Ψ hΨ_prop hΨ_mono hΨ_nt
      let S' : Finset (EdgeIdx k) := H'.edgeFinset.subtype (fun e => ¬e.IsDiag)
      have hH'S : graphOfEdgeSet S' = H' := by
        ext u v
        simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_subtype, S',
          SimpleGraph.mem_edgeFinset, Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨_, e, _, he, heuv⟩; rw [heuv] at he; exact he
        · intro huv; exact ⟨huv.ne, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv.ne, huv, rfl⟩
      have hmob_Ψ : mobiusCoeff (graphBoolFun Ψ k) S' ≠ 0 := by
        rwa [mobiusCoeff_graphBoolFun_eq_altEnum, hH'S]
      -- Identify `graphBoolFun Ψ k` with `restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ =>
      -- true)`.
      let eJ : EdgeIdx k ≃ {e : EdgeIdx (k + 1) // e ∈ Jold} :=
        { toFun := fun e => ⟨castEmb e, Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
          invFun := fun ⟨e, he⟩ => (Finset.mem_map.mp he).choose
          left_inv := fun e =>
            castEmb.injective
              (Finset.mem_map.mp (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩)).choose_spec.2
          right_inv := fun ⟨e, he⟩ => Subtype.ext (Finset.mem_map.mp he).choose_spec.2 }
      have hrest_eq : ∀ y : {e : EdgeIdx (k + 1) // e ∈ Jold} → Bool,
          restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ => true) y =
            graphBoolFun Ψ k (fun e => y (eJ e)) := by
        intro y
        rw [restrictFun_apply, graphBoolFun_apply, graphBoolFun_apply, hΨ_eval]
        congr 1
        ext u v
        simp only [graphOfBits_adj, addUniversalVertex, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨hne, ed, hed, htrue, heq⟩
          refine ⟨hne, ?_⟩
          by_cases hu : u = Fin.last k
          · exact Or.inl hu
          · by_cases hv : v = Fin.last k
            · exact Or.inr (Or.inl hv)
            · have hmemJ : ⟨ed, hed⟩ ∈ Jold := by
                rw [hJold_iff]; dsimp only; rw [heq]
                simp [Ne.symm hu, Ne.symm hv]
              simp only [hmemJ, ↓reduceDIte] at htrue
              have hu' : u.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.2)
                (fun h => hu (Fin.ext h))
              have hv' : v.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2)
                (fun h => hv (Fin.ext h))
              have hne' : (⟨u.1, hu'⟩ : Fin k) ≠ ⟨v.1, hv'⟩ :=
                fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
              refine Or.inr (Or.inr ⟨hu', hv', hne', s(⟨u.1, hu'⟩, ⟨v.1, hv'⟩),
                by simpa [Sym2.mk_isDiag_iff] using hne', ?_, rfl⟩)
              have heJeq : eJ ⟨s(⟨u.1, hu'⟩, ⟨v.1, hv'⟩),
                by simpa [Sym2.mk_isDiag_iff] using hne'⟩ =
                  ⟨⟨ed, hed⟩, hmemJ⟩ := by
                apply Subtype.ext; apply Subtype.ext
                simp [eJ, castEmb, heq, Fin.castSucc]
              rwa [heJeq]
        · rintro ⟨hne, h⟩
          have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
          refine ⟨hne, s(u, v), hed, ?_, rfl⟩
          rcases h with rfl | rfl | ⟨hu, hv, _, ed, hed', hy, heq⟩
          · have hnotJ : ⟨s(Fin.last k, v), hed⟩ ∉ Jold := by rw [hJold_iff]; simp
            simp [hnotJ]
          · have hnotJ : ⟨s(u, Fin.last k), hed⟩ ∉ Jold := by rw [hJold_iff]; simp
            simp [hnotJ]
          · have hu_ne : u ≠ Fin.last k := fun h => by subst h; simp at hu
            have hv_ne : v ≠ Fin.last k := fun h => by subst h; simp at hv
            have hmemJ : ⟨s(u, v), hed⟩ ∈ Jold := by
              rw [hJold_iff]; simp [Ne.symm hu_ne, Ne.symm hv_ne]
            simp only [hmemJ, ↓reduceDIte]
            have heJeq : eJ ⟨ed, hed'⟩ = ⟨⟨s(u, v), hed⟩, hmemJ⟩ := by
              apply Subtype.ext; apply Subtype.ext
              simp [eJ, castEmb, heq, Fin.castSucc]
            rwa [← heJeq]
      have hmob_rest : mobiusCoeff
          (restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ => true))
          (S'.map eJ.toEmbedding) ≠ 0 := by
        have hfun : restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ => true) =
            fun y => graphBoolFun Ψ k (fun e => y (eJ e)) := funext hrest_eq
        rw [hfun, mobiusCoeff_comp_equiv]
        exact hmob_Ψ
      obtain ⟨T, _, hmob_E⟩ := exists_mobiusCoeff_ne_zero_of_restrictFun hmob_rest
      let E : Finset (EdgeIdx (k + 1)) :=
        (S'.map eJ.toEmbedding).map (Function.Embedding.subtype _) ∪ T
      refine ⟨graphOfEdgeSet E, ?_, ?_⟩
      · rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
      · refine hH'sub.trans (hasSubgraphCopy_iff_exists_emb.mpr ⟨Fin.castSuccEmb,
        fun u v huv => ?_⟩)
        have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv.ne
        have hmemS' : ⟨s(u, v), hed⟩ ∈ S' :=
          Finset.mem_subtype.mpr (SimpleGraph.mem_edgeFinset.mpr huv)
        have hmemE : castEmb ⟨s(u, v), hed⟩ ∈ E :=
          Finset.mem_union_left T (Finset.mem_map.mpr
            ⟨eJ ⟨s(u, v), hed⟩, Finset.mem_map.mpr ⟨⟨s(u, v), hed⟩, hmemS', rfl⟩, rfl⟩)
        exact (graphOfEdgeSet_adj E).mpr
          ⟨(Fin.castSucc_injective k).ne huv.ne, Finset.mem_map.mpr ⟨castEmb ⟨s(u, v), hed⟩, hmemE,
            rfl⟩⟩
    -- Case 2: `Φ(K_k + K_1) = 0` (adding an isolated vertex).
    · by_cases hcase2 : Φ.toFun (k + 1) cliqueIsoGraph = 0
      · let Ψ : GraphInvariant (ZMod p) :=
          { toFun := fun m G =>
              if hm : m = k then Φ.toFun (k +
                1) (addIsolatedVertex (G.map (finCongr hm).toEmbedding))
              else 0
            map_iso := fun {m} {G₁} {G₂} ⟨iso⟩ => by
              split_ifs with hm
              · subst hm
                refine Φ.map_iso ⟨{
                  toEquiv :=
                    { toFun := fun u =>
                        if hu : u.1 < k then (iso ⟨u.1, hu⟩).castSucc else Fin.last k
                      invFun := fun u =>
                        if hu : u.1 < k then (iso.symm ⟨u.1, hu⟩).castSucc else Fin.last k
                      left_inv := fun u => by
                        by_cases hu : u.1 < k
                        · simp [hu, Fin.castSucc]
                        · have hlast : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                          simp [hlast]
                      right_inv := fun u => by
                        by_cases hu : u.1 < k
                        · simp [hu, Fin.castSucc]
                        · have hlast : u = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                          simp [hlast] }
                  map_rel_iff' := by
                    intro u v
                    dsimp only [addIsolatedVertex, Equiv.coe_fn_mk]
                    by_cases hu : u.1 < k <;> by_cases hv : v.1 < k
                    · simp only [hu, hv, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, exists_true_left]
                      simpa using iso.map_rel_iff
                    · simp [hu, hv]
                    · simp [hu, hv]
                    · simp [hu, hv] }⟩
              · rfl }
        have hΨ_eval (G : SimpleGraph (Fin k)) : Ψ.toFun k G =
          Φ.toFun (k + 1) (addIsolatedVertex G) := by
          simp only [Ψ, ↓reduceDIte]
          have heq : G.map (finCongr rfl).toEmbedding = G := by ext u v; simp
          rw [heq]
        have hΨ_prop : Ψ.IsGraphProperty := by
          rw [GraphInvariant.isGraphProperty_iff]
          intro m G
          by_cases hm : m = k
          · subst hm; rw [hΨ_eval]; exact hprop' (k + 1) _
          · left; simp [Ψ, hm]
        have hΨ_mono : Ψ.IsMonotonePropOn k := by
          rw [GraphInvariant.isMonotonePropOn_iff]
          intro G₁ G₂ hle h1
          rw [hΨ_eval] at h1 ⊢
          refine hmono' (addIsolatedVertex G₁) (addIsolatedVertex G₂) ?_ h1
          rintro u v ⟨hu, hv, hadj⟩
          exact ⟨hu, hv, hle hadj⟩
        have hΨ_nt : ¬Ψ.IsKTrivial k := by
          rw [GraphInvariant.not_isKTrivial_iff]
          refine ⟨⊥, ⊤, ?_⟩
          rw [hΨ_eval, hΨ_eval]
          have hbot_eq : addIsolatedVertex (⊥ : SimpleGraph (Fin k)) = ⊥ := by
            ext u v; simp [addIsolatedVertex]
          rw [hbot_eq, hbot]
          change 1 ≠ Φ.toFun (k + 1) cliqueIsoGraph
          rw [hcase2]; exact one_ne_zero
        obtain ⟨H', hH'ne, hH'sub⟩ := ih Ψ hΨ_prop hΨ_mono hΨ_nt
        let S' : Finset (EdgeIdx k) := H'.edgeFinset.subtype (fun e => ¬e.IsDiag)
        have hH'S : graphOfEdgeSet S' = H' := by
          ext u v
          simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_subtype, S',
            SimpleGraph.mem_edgeFinset, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨_, e, _, he, heuv⟩; rw [heuv] at he; exact he
          · intro huv; exact ⟨huv.ne, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv.ne, huv, rfl⟩
        have hmob_Ψ : mobiusCoeff (graphBoolFun Ψ k) S' ≠ 0 := by
          rwa [mobiusCoeff_graphBoolFun_eq_altEnum, hH'S]
        let eJ : EdgeIdx k ≃ {e : EdgeIdx (k + 1) // e ∈ Jold} :=
          { toFun := fun e => ⟨castEmb e, Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
            invFun := fun ⟨e, he⟩ => (Finset.mem_map.mp he).choose
            left_inv := fun e =>
            castEmb.injective
              (Finset.mem_map.mp (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩)).choose_spec.2
            right_inv := fun ⟨e, he⟩ => Subtype.ext (Finset.mem_map.mp he).choose_spec.2 }
        have hrest_eq : ∀ y : {e : EdgeIdx (k + 1) // e ∈ Jold} → Bool,
            restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ => false) y =
              graphBoolFun Ψ k (fun e => y (eJ e)) := by
          intro y
          rw [restrictFun_apply, graphBoolFun_apply, graphBoolFun_apply, hΨ_eval]
          congr 1
          ext u v
          simp only [graphOfBits_adj, addIsolatedVertex, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨hne, ed, hed, htrue, heq⟩
            by_cases hmemJ : ⟨ed, hed⟩ ∈ Jold
            · simp only [hmemJ, ↓reduceDIte] at htrue
              have hnotlast := (hJold_iff ⟨ed, hed⟩).mp hmemJ
              dsimp only at hnotlast
              rw [heq, Sym2.mem_iff, not_or] at hnotlast
              have hu' : u.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.2)
                (fun h => hnotlast.1 (Fin.ext h.symm))
              have hv' : v.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2)
                (fun h => hnotlast.2 (Fin.ext h.symm))
              have hne' : (⟨u.1, hu'⟩ : Fin k) ≠ ⟨v.1, hv'⟩ :=
                fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
              refine ⟨hu', hv', hne', s(⟨u.1, hu'⟩, ⟨v.1, hv'⟩),
                by simpa [Sym2.mk_isDiag_iff] using hne', ?_, rfl⟩
              have heJeq : eJ ⟨s(⟨u.1, hu'⟩, ⟨v.1, hv'⟩),
                by simpa [Sym2.mk_isDiag_iff] using hne'⟩ =
                  ⟨⟨ed, hed⟩, hmemJ⟩ := by
                apply Subtype.ext; apply Subtype.ext
                simp [eJ, castEmb, heq, Fin.castSucc]
              rwa [heJeq]
            · simp [hmemJ] at htrue
          · rintro ⟨hu, hv, hne', ed, hed', hy, heq⟩
            have hne : u ≠ v := fun h => hne' (Fin.ext (by simpa using congrArg Fin.val h))
            have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
            have hu_ne : u ≠ Fin.last k := fun h => by subst h; simp at hu
            have hv_ne : v ≠ Fin.last k := fun h => by subst h; simp at hv
            have hmemJ : ⟨s(u, v), hed⟩ ∈ Jold := by
              rw [hJold_iff]; simp [Ne.symm hu_ne, Ne.symm hv_ne]
            refine ⟨hne, s(u, v), hed, ?_, rfl⟩
            simp only [hmemJ, ↓reduceDIte]
            have heJeq : eJ ⟨ed, hed'⟩ = ⟨⟨s(u, v), hed⟩, hmemJ⟩ := by
              apply Subtype.ext; apply Subtype.ext
              simp [eJ, castEmb, heq, Fin.castSucc]
            rwa [← heJeq]
        have hmob_rest : mobiusCoeff
            (restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ => false))
            (S'.map eJ.toEmbedding) ≠ 0 := by
          have hfun : restrictFun (graphBoolFun Φ (k + 1)) Jold (fun _ => false) =
              fun y => graphBoolFun Ψ k (fun e => y (eJ e)) := funext hrest_eq
          rw [hfun, mobiusCoeff_comp_equiv]
          exact hmob_Ψ
        obtain ⟨T, _, hmob_E⟩ := exists_mobiusCoeff_ne_zero_of_restrictFun hmob_rest
        let E : Finset (EdgeIdx (k + 1)) :=
          (S'.map eJ.toEmbedding).map (Function.Embedding.subtype _) ∪ T
        refine ⟨graphOfEdgeSet E, ?_, ?_⟩
        · rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
        · refine hH'sub.trans (hasSubgraphCopy_iff_exists_emb.mpr ⟨Fin.castSuccEmb,
          fun u v huv => ?_⟩)
          have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv.ne
          have hmemS' : ⟨s(u, v), hed⟩ ∈ S' :=
            Finset.mem_subtype.mpr (SimpleGraph.mem_edgeFinset.mpr huv)
          have hmemE : castEmb ⟨s(u, v), hed⟩ ∈ E :=
            Finset.mem_union_left T (Finset.mem_map.mpr
              ⟨eJ ⟨s(u, v), hed⟩, Finset.mem_map.mpr ⟨⟨s(u, v), hed⟩, hmemS', rfl⟩, rfl⟩)
          exact (graphOfEdgeSet_adj E).mpr
            ⟨(Fin.castSucc_injective k).ne huv.ne, Finset.mem_map.mpr ⟨castEmb ⟨s(u, v), hed⟩,
              hmemE, rfl⟩⟩
      -- Case 3: `Φ(K_{1, k}) = 0` and `Φ(K_k + K_1) = 1`.
      · have hstar0 : Φ.toFun (k + 1) starGraph = 0 := by
          rcases hprop' (k + 1) starGraph with h0 | h1
          · exact h0
          · exact (hcase1 h1).elim
        have hcliq1 : Φ.toFun (k + 1) cliqueIsoGraph = 1 := by
          rcases hprop' (k + 1) cliqueIsoGraph with h0 | h1
          · exact (hcase2 h0).elim
          · exact h1
        let s : ℕ := p ^ (ℓ - 1)
        have hs_pos : 0 < s := pow_pos hp_pos _
        have h2s_le : 2 * s ≤ p ^ ℓ := by
          have : p ^ ℓ = p * s := by dsimp [s]; rw [← pow_succ']; congr 1; omega
          nlinarith
        let r : ℕ := k + 1 - 2 * s
        have hr_pos : 0 < r := by dsimp [r, k]; omega
        have hrs : r + 2 * s = k + 1 := by dsimp [r, k]; omega
        -- Partition `Fin (k + 1)` into `U = [0, r)`, `V = [r, r + s)`, `W = [r + s, r + 2s)`.
        -- `Hstar` is a clique on `U ∪ V` and isolated on `W`.
        let Hstar : SimpleGraph (Fin (k + 1)) :=
          { Adj := fun a b => a ≠ b ∧ a.1 < r + s ∧ b.1 < r + s
            symm := ⟨fun _ _ ⟨hne, ha, hb⟩ => ⟨hne.symm, hb, ha⟩⟩
            loopless := ⟨fun _ h => h.1 rfl⟩ }
        let J : Finset (EdgeIdx (k + 1)) :=
          Finset.univ.filter fun ed =>
            ∃ u v : Fin (k + 1),
              r ≤ u.1 ∧ u.1 < r + s ∧ r + s ≤ v.1 ∧ ed.1 = s(u, v)
        have hJ_card : J.card = p ^ (2 * (ℓ - 1)) := by
          have hbij : J.card = (Finset.univ : Finset (Fin s × Fin s)).card := by
            symm
            refine Finset.card_bij
              (fun q _ =>
                ⟨s(⟨r + q.1.1, by omega⟩, ⟨r + s + q.2.1, by omega⟩), by
                  rw [Sym2.mk_isDiag_iff]
                  intro hEq
                  have := congrArg Fin.val hEq
                  dsimp only at this; omega⟩) ?_ ?_ ?_
            · intro q _
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨r + q.1.1, by omega⟩, ⟨r + s + q.2.1, by omega⟩,
                 by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
              have hEq' := congrArg Subtype.val hEq
              rcases Sym2.eq_iff.mp hEq' with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact Prod.ext
                  (Fin.ext (by have := congrArg Fin.val h1; dsimp only at this ⊢; omega))
                  (Fin.ext (by have := congrArg Fin.val h2; dsimp only at this ⊢; omega))
              · have := congrArg Fin.val h1; dsimp only at this; omega
            · intro ed hed
              rcases (Finset.mem_filter.mp hed).2 with ⟨u, v, hu1, hu2, hv1, heq⟩
              refine ⟨(⟨u.1 - r, by omega⟩, ⟨v.1 - (r + s), by omega⟩), Finset.mem_univ _,
                Subtype.ext ?_⟩
              have hu_eq : (⟨r + (u.1 - r), by omega⟩ : Fin (k + 1)) = u :=
                Fin.ext (by dsimp only; omega)
              have hv_eq : (⟨r + s + (v.1 - (r + s)), by omega⟩ : Fin (k + 1)) = v :=
                Fin.ext (by dsimp only; omega)
              dsimp only
              rw [hu_eq, hv_eq, heq]
          rw [hbij]
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, s]
          rw [← pow_add, two_mul]
        let g : ({e : EdgeIdx (k + 1) // e ∈ J} → Bool) → ZMod p :=
          restrictFun (graphBoolFun Φ (k + 1)) J (bitsOfGraph Hstar)
        have hg_false : g (fun _ => false) = 1 := by
          have hgraph : graphOfBits (fun e : EdgeIdx (k + 1) =>
              if _h : e ∈ J then false else bitsOfGraph Hstar e) = Hstar := by
            ext x y
            simp only [graphOfBits_adj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, Function.Embedding.coe_subtype, Subtype.exists]
            constructor
            · rintro ⟨_, ed, hed, htrue, heq⟩
              by_cases hJ : ⟨ed, hed⟩ ∈ J
              · simp [hJ] at htrue
              · simp only [hJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq] at htrue
                rw [heq] at htrue; exact htrue
            · intro hxy
              have hed : ¬s(x, y).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hxy.ne
              have hnotJ : ⟨s(x, y), hed⟩ ∉ J := by
                intro hJ
                rcases (Finset.mem_filter.mp hJ).2 with ⟨u, v, _, _, hv1, hab⟩
                rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd hxy.2.2 (by omega)
                · exact absurd hxy.2.1 (by omega)
              refine ⟨hxy.ne, s(x, y), hed, ?_, rfl⟩
              simp only [hnotJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq,
                SimpleGraph.mem_edgeSet]
              exact hxy
          dsimp only [g]
          rw [restrictFun_apply, graphBoolFun_apply, hgraph]
          -- `Hstar ≤ cliqueIsoGraph` since `r + s ≤ k` (as `s ≥ 1`).
          have hle : Hstar ≤ cliqueIsoGraph := by
            rintro u v ⟨hne, hu, hv⟩
            exact ⟨by omega, by omega,
              fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))⟩
          exact hmono' cliqueIsoGraph Hstar hle hcliq1
        have hg_true : g (fun _ => true) = 0 := by
          dsimp only [g]
          rw [restrictFun_apply, graphBoolFun_apply]
          let G1 := graphOfBits (fun e : EdgeIdx (k + 1) =>
            if _h : e ∈ J then true else bitsOfGraph Hstar e)
          change Φ.toFun (k + 1) G1 = 0
          -- Vertex `v₀ = ⟨r, _⟩` is universal in `G1`, so `starGraph` embeds into `G1`.
          let v₀ : Fin (k + 1) := ⟨r, by omega⟩
          let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap v₀ (Fin.last k)
          have hsub : starGraph.map σ.toEmbedding ≤ G1 := by
            intro a b hab
            rcases hab with ⟨_, x, y, hxy, rfl, rfl⟩
            have hne : σ x ≠ σ y := σ.injective.ne hxy.1
            have hlast : x = Fin.last k ∨ y = Fin.last k := by
              rcases hxy.2 with h | h | ⟨_, _, hbot'⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact (by simp at hbot')
            have hv0_mem : σ x = v₀ ∨ σ y = v₀ := by
              rcases hlast with rfl | rfl
              · left; simp [σ]
              · right; simp [σ]
            have hed : ¬s(σ x, σ y).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
            refine (graphOfBits_adj _).mpr ⟨hne, Finset.mem_map.mpr ⟨⟨s(σ x, σ y), hed⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
            by_cases hJ : ⟨s(σ x, σ y), hed⟩ ∈ J
            · simp [hJ]
            · simp only [hJ, ↓reduceDIte, bitsOfGraph_apply, decide_eq_true_eq,
                SimpleGraph.mem_edgeSet]
              refine ⟨hne, ?_, ?_⟩
              · rcases hv0_mem with hx0 | hy0
                · rw [hx0]; dsimp [v₀]; omega
                · by_contra hge
                  apply hJ
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, σ y, σ x, by rw [hy0],
                     by rw [hy0]; dsimp [v₀]; omega, by omega, Sym2.eq_swap⟩
              · rcases hv0_mem with hx0 | hy0
                · by_contra hge
                  apply hJ
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, σ x, σ y, by rw [hx0],
                     by rw [hx0]; dsimp [v₀]; omega, by omega, rfl⟩
                · rw [hy0]; dsimp [v₀]; omega
          rcases hprop' (k + 1) G1 with h0 | h1
          · exact h0
          · exfalso
            have h1' : Φ.toFun (k + 1) (starGraph.map σ.toEmbedding) = 1 :=
              hmono' G1 _ hsub h1
            have hiso : starGraph ≃g starGraph.map σ.toEmbedding := SimpleGraph.Iso.map σ _
            rw [← Φ.map_iso ⟨hiso⟩, hstar0] at h1'
            exact one_ne_zero h1'.symm
        have hg_trans : IsTransitiveBoolFun g := by
          rw [isTransitiveBoolFun_iff]
          intro e₁ e₂
          rcases (Finset.mem_filter.mp e₁.2).2 with ⟨u₁, v₁, hu₁l, hu₁u, hv₁l, he₁⟩
          rcases (Finset.mem_filter.mp e₂.2).2 with ⟨u₂, v₂, hu₂l, hu₂u, hv₂l, he₂⟩
          let σ : Equiv.Perm (Fin (k + 1)) := (Equiv.swap u₁ u₂).trans (Equiv.swap v₁ v₂)
          have hσ_lt (x : Fin (k + 1)) : (σ x).1 < r + s ↔ x.1 < r + s := by
            have hsw_u (z : Fin (k + 1)) : (Equiv.swap u₁ u₂ z).1 < r + s ↔ z.1 < r + s := by
              by_cases h1 : z = u₁
              · subst h1; simp [hu₁u, hu₂u]
              · by_cases h2 : z = u₂
                · subst h2; simp [hu₁u, hu₂u]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have hsw_v (z : Fin (k + 1)) : (Equiv.swap v₁ v₂ z).1 < r + s ↔ z.1 < r + s := by
              by_cases h1 : z = v₁
              · rw [h1, Equiv.swap_apply_left]
                simp [show ¬v₁.1 < r + s by omega, show ¬v₂.1 < r + s by omega]
              · by_cases h2 : z = v₂
                · rw [h2, Equiv.swap_apply_right]
                  simp [show ¬v₁.1 < r + s by omega, show ¬v₂.1 < r + s by omega]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact (hsw_v _).trans (hsw_u x)
          have hσ_ge_r (x : Fin (k + 1)) : r ≤ (σ x).1 ↔ r ≤ x.1 := by
            have hsw_u (z : Fin (k + 1)) : r ≤ (Equiv.swap u₁ u₂ z).1 ↔ r ≤ z.1 := by
              by_cases h1 : z = u₁
              · rw [h1, Equiv.swap_apply_left]; simp [hu₁l, hu₂l]
              · by_cases h2 : z = u₂
                · rw [h2, Equiv.swap_apply_right]; simp [hu₁l, hu₂l]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have hsw_v (z : Fin (k + 1)) : r ≤ (Equiv.swap v₁ v₂ z).1 ↔ r ≤ z.1 := by
              by_cases h1 : z = v₁
              · rw [h1, Equiv.swap_apply_left]
                simp [show r ≤ v₁.1 by omega, show r ≤ v₂.1 by omega]
              · by_cases h2 : z = v₂
                · rw [h2, Equiv.swap_apply_right]
                  simp [show r ≤ v₁.1 by omega, show r ≤ v₂.1 by omega]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact (hsw_v _).trans (hsw_u x)
          have hσH : ∀ x y, Hstar.Adj (σ x) (σ y) ↔ Hstar.Adj x y := by
            intro x y; dsimp [Hstar]
            rw [σ.injective.eq_iff, hσ_lt, hσ_lt]
          have hσJ : ∀ e : EdgeIdx (k + 1), edgePerm σ e ∈ J ↔ e ∈ J := by
            intro ⟨ed, hed⟩
            induction ed using Sym2.ind with
            | _ x y =>
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, edgePerm_val,
                Sym2.map_mk]
              constructor
              · rintro ⟨a, b, ha1, ha2, hb1, hab⟩
                rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨x, y, (hσ_ge_r x).mp (h1 ▸ ha1), (hσ_lt x).mp (h1 ▸ ha2),
                    by have := (hσ_lt y).not.mp (by rw [h2]; omega); omega, rfl⟩
                · exact ⟨y, x, (hσ_ge_r y).mp (h2 ▸ ha1), (hσ_lt y).mp (h2 ▸ ha2),
                    by have := (hσ_lt x).not.mp (by rw [h1]; omega); omega, Sym2.eq_swap⟩
              · rintro ⟨a, b, ha1, ha2, hb1, hab⟩
                rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨σ x, σ y, (hσ_ge_r x).mpr ha1, (hσ_lt x).mpr ha2,
                    by have := (hσ_lt y).not.mpr (by omega); omega, rfl⟩
                · exact ⟨σ y, σ x, (hσ_ge_r y).mpr ha1, (hσ_lt y).mpr ha2,
                    by have := (hσ_lt x).not.mpr (by omega); omega, Sym2.eq_swap⟩
          let πJ : Equiv.Perm {e : EdgeIdx (k + 1) // e ∈ J} :=
            { toFun := fun ⟨e, he⟩ => ⟨edgePerm σ e, (hσJ e).mpr he⟩
              invFun := fun ⟨e, he⟩ =>
                ⟨(edgePerm σ).symm e, (hσJ _).mp (by simpa using he)⟩
              left_inv := fun ⟨e, _⟩ => Subtype.ext ((edgePerm σ).symm_apply_apply e)
              right_inv := fun ⟨e, _⟩ => Subtype.ext ((edgePerm σ).apply_symm_apply e) }
          refine ⟨πJ, isBoolFunAut_restrict_of_graphAut Φ Hstar J σ hσH hσJ, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          have hσu : σ u₁ = u₂ := by
            dsimp [σ]
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
              (fun h => by rw [h] at hu₂u; omega) (fun h => by rw [h] at hu₂u; omega)]
          have hσv : σ v₁ = v₂ := by
            have hv1u1 : v₁ ≠ u₁ := fun h => by rw [h] at hv₁l; omega
            have hv1u2 : v₁ ≠ u₂ := fun h => by rw [h] at hv₁l; omega
            dsimp [σ]
            rw [Equiv.swap_apply_of_ne_of_ne hv1u1 hv1u2, Equiv.swap_apply_left]
          change (edgePerm σ e₁.1).1 = e₂.1.1
          rw [he₂]
          rcases e₁ with ⟨⟨ed₁, hed₁⟩, _⟩
          dsimp only at he₁ ⊢
          subst he₁
          simp [edgePerm_val, hσu, hσv]
        have hcard_sub : Fintype.card {e : EdgeIdx (k + 1) // e ∈ J} = p ^ (2 * (ℓ - 1)) := by
          rw [Fintype.card_coe, hJ_card]
        have hmob_g : mobiusCoeff g Finset.univ ≠ 0 :=
          mobiusCoeff_univ_ne_zero_of_transitive_prime_pow hp.out hcard_sub hg_trans
            (by rw [hg_false, hg_true]; exact one_ne_zero)
        obtain ⟨T, _, hmob_E⟩ := exists_mobiusCoeff_ne_zero_of_restrictFun hmob_g
        let E : Finset (EdgeIdx (k + 1)) :=
          (Finset.univ : Finset {e : EdgeIdx (k +
            1) // e ∈ J}).map (Function.Embedding.subtype _) ∪ T
        refine ⟨graphOfEdgeSet E, ?_, ?_⟩
        · rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
        · rw [hasSubgraphCopy_iff_exists_emb]
          let f : Fin s ⊕ Fin s → Fin (k + 1) :=
            Sum.elim (fun i => ⟨r + i.1, by omega⟩) (fun j => ⟨r + s + j.1, by omega⟩)
          have hfinj : Function.Injective f := by
            intro x y hxy
            cases x with
            | inl i =>
              cases y with
              | inl j =>
                exact congrArg Sum.inl (Fin.ext (by
                  have h := congrArg Fin.val hxy; dsimp only [f, Sum.elim] at h; omega))
              | inr j =>
                exfalso; have h := congrArg Fin.val hxy; dsimp only [f, Sum.elim] at h; omega
            | inr i =>
              cases y with
              | inl j =>
                exfalso; have h := congrArg Fin.val hxy; dsimp only [f, Sum.elim] at h; omega
              | inr j =>
                exact congrArg Sum.inr (Fin.ext (by
                  have h := congrArg Fin.val hxy; dsimp only [f, Sum.elim] at h; omega))
          refine ⟨⟨f, hfinj⟩, fun u v huv => ?_⟩
          have hed : ¬s(f u, f v).IsDiag := by
            rw [Sym2.mk_isDiag_iff]; exact hfinj.ne huv.ne
          have hmemJ : ⟨s(f u, f v), hed⟩ ∈ J := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            cases u with
            | inl i =>
              cases v with
              | inl _ => simp at huv
              | inr j => exact ⟨f (Sum.inl i), f (Sum.inr j), by dsimp [f]; omega,
                  by dsimp [f]; omega, by dsimp [f]; omega, rfl⟩
            | inr j =>
              cases v with
              | inl i => exact ⟨f (Sum.inl i), f (Sum.inr j), by dsimp [f]; omega,
                  by dsimp [f]; omega, by dsimp [f]; omega, Sym2.eq_swap⟩
              | inr _ => simp at huv
          have hmemE : ⟨s(f u, f v), hed⟩ ∈ E :=
            Finset.mem_union_left T (Finset.mem_map.mpr
              ⟨⟨⟨s(f u, f v), hed⟩, hmemJ⟩, Finset.mem_univ _, rfl⟩)
          exact (graphOfEdgeSet_adj E).mpr
            ⟨hfinj.ne huv.ne, Finset.mem_map.mpr ⟨⟨s(f u, f v), hed⟩, hmemE, rfl⟩⟩

/-- **Theorem 4.7 (`thm:alternating-enumerator-monotone`)**:
Let `k ≥ 1`, `p` prime, and `Φ` a monotone non-`k`-trivial graph property over `ZMod p`.
Then there exists a `k`-vertex graph `H` with `Φ↓(H) ≠ 0` (mod `p`) containing a copy of
`K_{ℓ, ℓ}` for some `ℓ > k / p^2`. -/
theorem alternating_enumerator_monotone {k p : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (Φ : GraphInvariant (ZMod p)) (hprop : Φ.IsGraphProperty)
    (hmono : Φ.IsMonotonePropOn k) (hnt : ¬Φ.IsKTrivial k) :
    ∃ (H : SimpleGraph (Fin k)) (ℓ : ℕ),
      (k : ℝ) / (p : ℝ) ^ 2 < (ℓ : ℝ) ∧ Φ.altEnum H ≠ 0 ∧
        HasSubgraphCopy (completeBipartiteGraph ℓ ℓ) H := by
  classical
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  by_cases hkp : k < p
  · -- Small regime `2 ≤ k < p`: `ℓ = 1 > k / p^2`, and any edge gives `K_{1, 1} ⊆ H`.
    obtain ⟨hbot, htop⟩ := monotone_bot_one_top_zero hprop hmono hnt
    have hdeg_pos : 1 ≤ totalDegree (graphBoolFun Φ k) := by
      by_contra hlt
      have h0 : totalDegree (graphBoolFun Φ k) = 0 := by omega
      have hconst := totalDegree_le_iff_mobiusCoeff_eq_zero.mp h0.le
      have heval_top : graphBoolFun Φ k (boolIndicator Finset.univ) =
          mobiusCoeff (graphBoolFun Φ k) ∅ := by
        rw [← sum_powerset_mobiusCoeff (graphBoolFun Φ k) Finset.univ, Finset.powerset_univ]
        rw [Finset.sum_eq_single ∅]
        · intro S _ hSne
          exact hconst S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne))
        · intro h; exact (h (Finset.mem_univ ∅)).elim
      have htop_eq : graphOfBits (boolIndicator (Finset.univ : Finset (EdgeIdx k))) = ⊤ := by
        ext u v
        simp only [graphOfBits_boolIndicator, graphOfEdgeSet_adj, top_adj, and_iff_left_iff_imp,
          Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists]
        intro huv
        exact ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv, rfl⟩
      have hbot_eq : graphOfBits (boolIndicator (∅ : Finset (EdgeIdx k))) = ⊥ := by
        ext u v; simp [graphOfBits_boolIndicator]
      have h0eq1 : (0 : ZMod p) = 1 := by
        calc (0 : ZMod p) = Φ.toFun k ⊤ := htop.symm
          _ = graphBoolFun Φ k (boolIndicator Finset.univ) := by
            rw [graphBoolFun_apply, htop_eq]
          _ = mobiusCoeff (graphBoolFun Φ k) ∅ := heval_top
          _ = graphBoolFun Φ k (boolIndicator ∅) := by
            rw [mobiusCoeff_empty]
            congr 1; ext e; simp [boolIndicator_apply]
          _ = Φ.toFun k ⊥ := by rw [graphBoolFun_apply, hbot_eq]
          _ = 1 := hbot
      exact one_ne_zero h0eq1.symm
    obtain ⟨H, hHcard, hHne⟩ := (totalDegree_graphBoolFun_ge_iff Φ le_rfl).mp hdeg_pos
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      refine ⟨H, 1, ?_, hHne, ?_⟩
      · have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        rw [div_lt_iff₀ hp2]
        have hlt : k < p * p := lt_of_lt_of_le hkp (Nat.le_mul_self p)
        have hltR : (k : ℝ) < (p : ℝ) * (p : ℝ) := by exact_mod_cast hlt
        have hsq : (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) := sq (p : ℝ)
        push_cast
        linarith
      · rw [hasSubgraphCopy_iff_exists_emb]
        let f : Fin 1 ⊕ Fin 1 → Fin k := Sum.elim (fun _ => u) (fun _ => v)
        have hfinj : Function.Injective f := by
          intro x y hxy
          cases x with
          | inl i =>
            cases y with
            | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
            | inr _ => exact (huv.ne hxy).elim
          | inr i =>
            cases y with
            | inl _ => exact (huv.ne hxy.symm).elim
            | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)
        refine ⟨⟨f, hfinj⟩, fun a b hab => ?_⟩
        cases a <;> cases b <;> simp at hab
        · exact huv
        · exact huv.symm
  · -- Main regime `p ≤ k`: take maximal `r ≥ 1` with `p^r ≤ k`.
    let r : ℕ := Nat.log p k
    have hr_ge1 : 1 ≤ r := Nat.le_log_of_pow_le hp.out.one_lt (by rw [pow_one]; omega)
    have hpr_le : p ^ r ≤ k := Nat.pow_log_le_self p (by omega)
    have hk_lt : k < p ^ (r + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt k
    let d : ℕ := k - p ^ r
    have hkd : p ^ r + d = k := by omega
    have hmain : ∀ m : ℕ, p ^ r + d = m →
        Φ.IsMonotonePropOn m → ¬Φ.IsKTrivial m →
        ∃ H : SimpleGraph (Fin m), Φ.altEnum H ≠ 0 ∧
          HasSubgraphCopy (completeBipartiteGraph (p ^ (r - 1)) (p ^ (r - 1))) H := by
      rintro _ rfl hm hnt'
      exact alternating_enumerator_monotone_aux hr_ge1 d Φ hprop hm hnt'
    obtain ⟨H, hHne, hHsub⟩ := hmain k hkd hmono hnt
    refine ⟨H, p ^ (r - 1), ?_, hHne, hHsub⟩
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    rw [div_lt_iff₀ hp2]
    have hpow : p ^ (r - 1) * p ^ 2 = p ^ (r + 1) := by
      rw [← pow_add]; congr 1; omega
    have hltR : (k : ℝ) < ((p ^ (r - 1) * p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (hpow ▸ hk_lt)
    push_cast at hltR ⊢
    linarith

/-- Characteristic-`0` consequence of Theorem 4.7 (`p = 2`): for any monotone non-`k`-trivial
graph property `Φ` over a characteristic-`0` commutative ring `R`, there is a `k`-vertex graph `H`
with `Φ↓(H) ≠ 0` containing `K_{ℓ, ℓ}` for some `ℓ > k / 4` (hence `|E(H)| ≥ ℓ^2 > k^2 / 16`). -/
theorem alternating_enumerator_monotone_charZero {R : Type*} [CommRing R] [CharZero R] {k : ℕ}
    (hk : 1 ≤ k) (Φ : GraphInvariant R) (hprop : Φ.IsGraphProperty)
    (hmono : Φ.IsMonotonePropOn k) (hnt : ¬Φ.IsKTrivial k) :
    ∃ (H : SimpleGraph (Fin k)) (ℓ : ℕ),
      (k : ℝ) / 4 < (ℓ : ℝ) ∧ Φ.altEnum H ≠ 0 ∧
        HasSubgraphCopy (completeBipartiteGraph ℓ ℓ) H := by
  classical
  have hprop' := GraphInvariant.isGraphProperty_iff.mp hprop
  have hmono' := GraphInvariant.isMonotonePropOn_iff.mp hmono
  -- Lift `{0, 1}`-valued `Φ` to `ℤ` and reduce to `ZMod 2`.
  let toInt (r : R) : ℤ := if r = 1 then 1 else 0
  let ΦZ : GraphInvariant ℤ := Φ.relabel toInt
  have hΦ_eq_cast (m : ℕ) (G : SimpleGraph (Fin m)) : (ΦZ.toFun m G : R) = Φ.toFun m G := by
    rcases hprop' m G with h0 | h1
    · simp [ΦZ, toInt, h0, zero_ne_one]
    · simp [ΦZ, toInt, h1]
  have hΦ_alt_cast (H : SimpleGraph (Fin k)) : (ΦZ.altEnum H : R) = Φ.altEnum H := by
    have hrel : ΦZ.relabel (Int.castRingHom R) = Φ := by
      ext m G
      rw [GraphInvariant.relabel_toFun]
      exact hΦ_eq_cast m G
    have hmap := ΦZ.map_altEnum (Int.castRingHom R) H
    rwa [hrel] at hmap
  let Φ2 : GraphInvariant (ZMod 2) := ΦZ.relabel (Int.castRingHom (ZMod 2))
  have hΦ2_prop : Φ2.IsGraphProperty := by
    rw [GraphInvariant.isGraphProperty_iff]
    intro m G
    rcases hprop' m G with h0 | h1
    · left; simp [Φ2, ΦZ, toInt, h0, zero_ne_one]
    · right; simp [Φ2, ΦZ, toInt, h1]
  have hΦ2_mono : Φ2.IsMonotonePropOn k := by
    rw [GraphInvariant.isMonotonePropOn_iff]
    intro G₁ G₂ hle h1
    rcases hprop' k G₁ with h0 | h1'
    · simp [Φ2, ΦZ, toInt, h0, zero_ne_one] at h1
    · have h2 := hmono' G₁ G₂ hle h1'
      simp [Φ2, ΦZ, toInt, h2]
  have hΦ2_nt : ¬Φ2.IsKTrivial k := by
    obtain ⟨hbot, htop⟩ := monotone_bot_one_top_zero hprop hmono hnt
    rw [GraphInvariant.not_isKTrivial_iff]
    refine ⟨⊥, ⊤, ?_⟩
    simp [Φ2, ΦZ, toInt, hbot, htop, zero_ne_one]
  obtain ⟨H, ℓ, hℓ, hH2, hHsub⟩ :=
    alternating_enumerator_monotone (p := 2) hk Φ2 hΦ2_prop hΦ2_mono hΦ2_nt
  refine ⟨H, ℓ, by norm_num at hℓ; exact hℓ, ?_, hHsub⟩
  intro hzero
  have hZ0 : ΦZ.altEnum H = 0 := by
    have : (ΦZ.altEnum H : R) = (0 : ℤ) := by simpa [hΦ_alt_cast H] using hzero
    exact Int.cast_injective this
  have h20 : Φ2.altEnum H = 0 := by
    rw [← ΦZ.map_altEnum (Int.castRingHom (ZMod 2)) H, hZ0, map_zero]
  exact hH2 h20

end MonotoneProperties


end Papers.arxiv_2407_07051
