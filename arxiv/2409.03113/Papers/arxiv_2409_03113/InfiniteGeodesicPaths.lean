/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03113.InfinitePaths

import PaperLib.Computability.BushyTree.KleeneTree

/-!
# One-Ended Graph Without Computable Geodesic Rays (Proposition 4.4 and Remark)

Formalizes Proposition 4.4 and the
following Remark (`main.tex` L676–685) on top of the highly
computable 1-ended box product `kleeneBoxProd` (`SeparationAttachFamilies.lean`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `infinite_kleeneBoxProd`: `V(kleeneBoxProd.toGraph)` is infinite.
* `no_computable_geodesic_ray_kleeneBoxProd` and `proposition_4_4`: no geodesic ray in
  `kleeneBoxProd` is computable.
* `exists_computable_ray_kleeneBoxProd`: by Theorem 4.2, `kleeneBoxProd` still admits a computable
  infinite simple path.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

theorem infinite_kleeneBoxProd : V(kleeneBoxProd.toGraph).Infinite := by
  rw [kleeneBoxProd.vertexSet_toGraph, kleeneBoxProd_verts]; exact Set.infinite_univ

private lemma kleeneBoxProd_edist_le (x y : ℕ × ℕ) :
    (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist x y ≤
      Computability.kleeneTreeNatGraph.edist x.1 y.1 +
        Computability.kleeneTreeNatGraph.edist x.2 y.2 := by
  obtain ⟨p₁, hp₁⟩ := Computability.kleeneTreeNatGraph.exists_walk_of_edist_ne_top
    (SimpleGraph.edist_ne_top_iff_reachable.mpr (Computability.isTree_kleeneTreeNatGraph.1 _ _))
  obtain ⟨p₂, hp₂⟩ := Computability.kleeneTreeNatGraph.exists_walk_of_edist_ne_top
    (SimpleGraph.edist_ne_top_iff_reachable.mpr (Computability.isTree_kleeneTreeNatGraph.1 _ _))
  have hlift1 : ∀ {a b : ℕ} (q : Computability.kleeneTreeNatGraph.Walk a b),
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist
        (a, x.2) (b, x.2) ≤ q.length := by
    intro a b q; induction q with
    | nil => simp
    | @cons a c b hadj q' ih =>
      have hstep : (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist
          (a, x.2) (c, x.2) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr
          (SimpleGraph.boxProd_adj.mpr (.inl ⟨hadj, rfl⟩))
      calc _ ≤ _ + _ := SimpleGraph.edist_triangle
        _ ≤ 1 + q'.length := add_le_add hstep.le ih
        _ = _ := by simp [SimpleGraph.Walk.length_cons, add_comm]
  have hlift2 : ∀ {a b : ℕ} (q : Computability.kleeneTreeNatGraph.Walk a b),
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist
        (y.1, a) (y.1, b) ≤ q.length := by
    intro a b q; induction q with
    | nil => simp
    | @cons a c b hadj q' ih =>
      have hstep : (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist
          (y.1, a) (y.1, c) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr
          (SimpleGraph.boxProd_adj.mpr (.inr ⟨hadj, rfl⟩))
      calc _ ≤ _ + _ := SimpleGraph.edist_triangle
        _ ≤ 1 + q'.length := add_le_add hstep.le ih
        _ = _ := by simp [SimpleGraph.Walk.length_cons, add_comm]
  calc (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist x y
      = (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist
          (x.1, x.2) (y.1, y.2) := rfl
    _ ≤ _ + _ := SimpleGraph.edist_triangle
    _ ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) := add_le_add (hlift1 p₁) (hlift2 p₂)
    _ = _ := by rw [hp₁, hp₂]

private lemma not_computable_ray_of_geodesic_projection
    {u : ℕ → ℕ} (hu_comp : Computable u) {c : ℕ → ℕ} (hc_comp : Computable c) (hc0 : c 0 = 0)
    (hc_step : ∀ n, c (n + 1) = c n ∨ c (n + 1) = c n + 1)
    (hc_unb : ∀ k : ℕ, ∃ n : ℕ, k ≤ c n)
    (hdist : ∀ m n, m ≤ n →
      Computability.kleeneTreeNatGraph.edist (u m) (u n) = ((c n - c m : ℕ) : ℕ∞)) :
    False := by
  have hc_mono : Monotone c := monotone_nat_of_le_succ fun n ↦ by
    rcases hc_step n with h | h <;> omega
  have hc_surj : ∀ k : ℕ, ∃ n : ℕ, c n = k := fun k ↦ by
    induction k with
    | zero => exact ⟨0, hc0⟩
    | succ k _ =>
      have hex : ∃ n, k + 1 ≤ c n := hc_unb (k + 1)
      have hn_ge := Nat.find_spec hex
      cases hn : Nat.find hex with
      | zero => rw [hn, hc0] at hn_ge; omega
      | succ m =>
        have hm_lt : c m < k + 1 := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
        rw [hn] at hn_ge
        exact ⟨m + 1, by rcases hc_step m with h | h <;> omega⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hc_surj k)
  have hidx_comp : Computable idx := by
    have hpred_c : Computable (fun p : ℕ × ℕ ↦ decide (c p.2 = p.1)) :=
      (Primrec.eq.decide).to_comp.comp (hc_comp.comp Computable.snd) Computable.fst
    have hpred : Partrec₂ (fun k n : ℕ ↦ Part.some (decide (c n = k))) := hpred_c.partrec.to₂
    refine (Partrec.rfind hpred).of_eq fun k ↦ ?_
    change Nat.rfind (fun n ↦ Part.some (decide (c n = k))) = Part.some (idx k)
    rw [Part.eq_some_iff]
    exact (@Nat.mem_rfind (fun n ↦ Part.some (decide (c n = k))) (idx k)).mpr
      ⟨by simp [idx, Nat.find_spec (hc_surj k)], fun {m} hm ↦ by
        simp [Nat.find_min (hc_surj k) hm]⟩
  have hidx_spec : ∀ k, c (idx k) = k := fun k ↦ Nat.find_spec (hc_surj k)
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
    by_contra hle; have := hc_mono (not_lt.mp hle); rw [hidx_spec, hidx_spec] at this; omega
  have hρ_inj : Function.Injective (fun k ↦ u (idx k)) := fun k₁ k₂ h ↦ by
    dsimp only at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hed := hdist (idx k₁) (idx k₂) (hidx_strict.monotone hlt.le)
      rw [hidx_spec, hidx_spec, h, SimpleGraph.edist_self] at hed
      have hsub0 : k₂ - k₁ = 0 := by exact_mod_cast hed.symm
      omega
    · have hed := hdist (idx k₂) (idx k₁) (hidx_strict.monotone hgt.le)
      rw [hidx_spec, hidx_spec, h, SimpleGraph.edist_self] at hed
      have hsub0 : k₁ - k₂ = 0 := by exact_mod_cast hed.symm
      omega
  have hρ_adj : ∀ k, Computability.kleeneTreeNatGraph.Adj (u (idx k)) (u (idx (k + 1))) :=
    fun k ↦ by
    rw [← SimpleGraph.edist_eq_one_iff_adj]
    have hed := hdist (idx k) (idx (k + 1)) (hidx_strict.monotone (Nat.le_succ k))
    rwa [hidx_spec, hidx_spec, Nat.add_sub_cancel_left] at hed
  exact Computability.not_computable_ray_kleeneTreeNatGraph ⟨fun k ↦ u (idx k), hρ_inj, hρ_adj⟩
    (hu_comp.comp hidx_comp)

private lemma coord_edist_le_steps {w : ℕ → ℕ}
    (hstep : ∀ k, w (k + 1) = w k ∨ Computability.kleeneTreeNatGraph.Adj (w k) (w (k + 1)))
    {m n : ℕ} (hmn : m ≤ n) :
    let c : ℕ → ℕ :=
      fun t ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ if w (k + 1) = w k then acc else acc + 1)
        t
    Computability.kleeneTreeNatGraph.edist (w m) (w n) ≤ ((c n - c m : ℕ) : ℕ∞) := by
  intro c
  induction hmn with
  | refl => simp
  | @step k hmk ih =>
    have hc_le : c m ≤ c k := (monotone_nat_of_le_succ fun j ↦ by
      change c j ≤ if w (j + 1) = w j then c j else c j + 1; split_ifs <;> omega) hmk
    rcases hstep k with heq | hadj
    · have hck : c (k + 1) = c k := by
        change (if w (k + 1) = w k then c k else c k + 1) = c k; simp only [heq, ↓reduceIte]
      rw [heq, hck]; exact ih
    · have hne : w (k + 1) ≠ w k := (Computability.kleeneTreeNatGraph.ne_of_adj hadj).symm
      have hck : c (k + 1) = c k + 1 := by
        change (if w (k + 1) = w k then c k else c k + 1) = c k + 1; simp only [hne, ↓reduceIte]
      calc _ ≤ _ + _ := SimpleGraph.edist_triangle
        _ ≤ ((c k - c m : ℕ) : ℕ∞) + 1 :=
          add_le_add ih (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj])
        _ = ((c (k + 1) - c m : ℕ) : ℕ∞) := by rw [hck]; norm_cast; omega

/-- **Proposition 4.4**: no geodesic
ray in `kleeneBoxProd` is computable. -/
theorem no_computable_geodesic_ray_kleeneBoxProd
    (r : kleeneBoxProd.inducedSimpleGraph.Ray)
    (hgeo : IsGeodesicRay kleeneBoxProd.inducedSimpleGraph r) :
    ¬ Computable (fun n : ℕ ↦ (r.1 n).1) := by
  intro hf_comp
  let f : ℕ → ℕ := fun n ↦ (r.1 n).1
  let u : ℕ → ℕ := fun n ↦ (f n).unpair.1
  let v : ℕ → ℕ := fun n ↦ (f n).unpair.2
  have hu_comp : Computable u := (Primrec.fst.comp Primrec.unpair).to_comp.comp hf_comp
  have hv_comp : Computable v := (Primrec.snd.comp Primrec.unpair).to_comp.comp hf_comp
  let hIso : kleeneBoxProd.inducedSimpleGraph ≃g
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph) :=
    { toFun := fun x ↦ x.1.unpair
      invFun := fun p ↦ ⟨Nat.pair p.1 p.2, kleeneBoxProd_verts ▸ Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (Nat.pair_unpair x.1)
      right_inv := fun p ↦ Nat.unpair_pair p.1 p.2
      map_rel_iff' := by simp }
  have hgeoB : ∀ m n, m ≤ n →
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).edist
        (f m).unpair (f n).unpair = ((n - m : ℕ) : ℕ∞) := fun m n hmn ↦
    (hIso.edist_eq (r.1 m) (r.1 n)).trans ((isGeodesicRay_def _ _).mp hgeo m n hmn)
  let c₁ : ℕ → ℕ :=
    fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ if u (k + 1) = u k then acc else acc + 1) n
  let c₂ : ℕ → ℕ :=
    fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ if v (k + 1) = v k then acc else acc + 1) n
  have mk_c_comp : ∀ (w : ℕ → ℕ), Computable w →
      Computable (fun n ↦
        Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ if w (k + 1) = w k then acc else acc + 1) n) :=
    fun w hw ↦ by
      have heq : Computable (fun q : ℕ × ℕ × ℕ ↦ decide (w (q.2.1 + 1) = w q.2.1)) :=
        (Primrec.eq.decide).to_comp.comp
          (hw.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
          (hw.comp (Computable.fst.comp Computable.snd))
      have hstep : Computable (fun q : ℕ × ℕ × ℕ ↦
          if w (q.2.1 + 1) = w q.2.1 then q.2.2 else q.2.2 + 1) :=
        ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).to_comp.comp
          (heq.pair ((Computable.snd.comp Computable.snd).pair (Computable.const 0)))).of_eq
          fun q ↦ by cases h : decide (w (q.2.1 + 1) = w q.2.1) with
            | false => simp [of_decide_eq_false h]
            | true => simp [of_decide_eq_true h]
      exact Computable.nat_rec Computable.id (Computable.const 0) hstep.to₂
  have hstep_adj : ∀ k, (u (k + 1) = u k ∧ Computability.kleeneTreeNatGraph.Adj (v k) (v (k + 1))) ∨
      (v (k + 1) = v k ∧ Computability.kleeneTreeNatGraph.Adj (u k) (u (k + 1))) := fun k ↦ by
    have h := (kleeneBoxProd.inducedSimpleGraph_adj _ _).mp (r.adj k)
    rw [kleeneBoxProd_adj, SimpleGraph.boxProd_adj] at h
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact .inr ⟨h2.symm, h1⟩
    · exact .inl ⟨h1.symm, h2⟩
  have hsum : ∀ n, c₁ n + c₂ n = n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      change (if u (k + 1) = u k then c₁ k else c₁ k + 1) +
        (if v (k + 1) = v k then c₂ k else c₂ k + 1) = k + 1
      rcases hstep_adj k with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have hne : v (k + 1) ≠ v k := (Computability.kleeneTreeNatGraph.ne_of_adj hv).symm
        simp only [hu, hne, ↓reduceIte]; omega
      · have hne : u (k + 1) ≠ u k := (Computability.kleeneTreeNatGraph.ne_of_adj hu).symm
        simp only [hv, hne, ↓reduceIte]; omega
  have hdist_both : ∀ m n, m ≤ n →
      Computability.kleeneTreeNatGraph.edist (u m) (u n) = ((c₁ n - c₁ m : ℕ) : ℕ∞) ∧
      Computability.kleeneTreeNatGraph.edist (v m) (v n) = ((c₂ n - c₂ m : ℕ) : ℕ∞) := by
    intro m n hmn
    have h1 := coord_edist_le_steps (w := u)
      (fun k ↦ (hstep_adj k).imp (·.1) (·.2)) hmn
    have h2 := coord_edist_le_steps (w := v)
      (fun k ↦ (hstep_adj k).symm.imp (·.1) (·.2)) hmn
    have hc1_le : c₁ m ≤ c₁ n := (monotone_nat_of_le_succ fun j ↦ by
      change c₁ j ≤ if u (j + 1) = u j then c₁ j else c₁ j + 1; split_ifs <;> omega) hmn
    have hc2_le : c₂ m ≤ c₂ n := (monotone_nat_of_le_succ fun j ↦ by
      change c₂ j ≤ if v (j + 1) = v j then c₂ j else c₂ j + 1; split_ifs <;> omega) hmn
    have hlb : ((n - m : ℕ) : ℕ∞) ≤
        Computability.kleeneTreeNatGraph.edist (u m) (u n) +
          Computability.kleeneTreeNatGraph.edist (v m) (v n) := by
      rw [← hgeoB m n hmn]; exact kleeneBoxProd_edist_le (f m).unpair (f n).unpair
    set d₁ := (Computability.kleeneTreeNatGraph.edist (u m) (u n)).toNat
    set d₂ := (Computability.kleeneTreeNatGraph.edist (v m) (v n)).toNat
    have hd1_eq : Computability.kleeneTreeNatGraph.edist (u m) (u n) = (d₁ : ℕ∞) :=
      (ENat.natCast_toNat (lt_of_le_of_lt h1 (ENat.natCast_lt_top _)).ne).symm
    have hd2_eq : Computability.kleeneTreeNatGraph.edist (v m) (v n) = (d₂ : ℕ∞) :=
      (ENat.natCast_toNat (lt_of_le_of_lt h2 (ENat.natCast_lt_top _)).ne).symm
    rw [hd1_eq] at h1 hlb; rw [hd2_eq] at h2 hlb
    have hd1_le : d₁ ≤ c₁ n - c₁ m := by exact_mod_cast h1
    have hd2_le : d₂ ≤ c₂ n - c₂ m := by exact_mod_cast h2
    have hd_sum : n - m ≤ d₁ + d₂ := by exact_mod_cast hlb
    have hm := hsum m; have hn := hsum n
    exact ⟨hd1_eq.trans (by rw [show d₁ = c₁ n - c₁ m by omega]),
      hd2_eq.trans (by rw [show d₂ = c₂ n - c₂ m by omega])⟩
  have hc1_step : ∀ n, c₁ (n + 1) = c₁ n ∨ c₁ (n + 1) = c₁ n + 1 := fun n ↦ by
    change (if u (n + 1) = u n then c₁ n else c₁ n + 1) = c₁ n ∨
      (if u (n + 1) = u n then c₁ n else c₁ n + 1) = c₁ n + 1
    split_ifs <;> simp
  have hc2_step : ∀ n, c₂ (n + 1) = c₂ n ∨ c₂ (n + 1) = c₂ n + 1 := fun n ↦ by
    change (if v (n + 1) = v n then c₂ n else c₂ n + 1) = c₂ n ∨
      (if v (n + 1) = v n then c₂ n else c₂ n + 1) = c₂ n + 1
    split_ifs <;> simp
  rcases Classical.em (∀ k : ℕ, ∃ n : ℕ, k ≤ c₁ n) with hunb1 | hunb1
  · exact not_computable_ray_of_geodesic_projection hu_comp (mk_c_comp u hu_comp) rfl
      hc1_step hunb1 (fun m n hmn ↦ (hdist_both m n hmn).1)
  · obtain ⟨K, hK⟩ := not_forall.mp hunb1
    simp only [not_exists, not_le] at hK
    exact not_computable_ray_of_geodesic_projection hv_comp (mk_c_comp v hv_comp) rfl
      hc2_step (fun k ↦ ⟨k + K, by
        change k ≤ c₂ (k + K); have := hK (k + K); have := hsum (k + K); omega⟩)
      (fun m n hmn ↦ (hdist_both m n hmn).2)

/-- **Proposition 4.4** (`\label{graph-with-no-computable-infinite-geodesic-paths}`,
`main.tex` L676–682): there exists a highly computable connected
1-ended graph with no computable geodesic infinite path. -/
theorem proposition_4_4 :
    ∃ G : SubNatSimpleGraph,
      IsHighlyComputable G ∧
      G.toGraph.Connected ∧
      V(G.toGraph).Infinite ∧
      G.ends = 1 ∧
      ∀ r : G.inducedSimpleGraph.Ray, IsGeodesicRay G.inducedSimpleGraph r →
        ¬ Computable (fun n : ℕ ↦ (r.1 n).1) :=
  ⟨kleeneBoxProd, isHighlyComputable_kleeneBoxProd, connected_kleeneBoxProd,
    infinite_kleeneBoxProd, ends_kleeneBoxProd_eq_one,
    no_computable_geodesic_ray_kleeneBoxProd⟩

/-- **Remark (`main.tex` L683–685)**: although `kleeneBoxProd` admits no computable geodesic ray,
it admits a computable infinite simple path by Theorem 4.2. -/
theorem exists_computable_ray_kleeneBoxProd :
    ∃ r : kleeneBoxProd.inducedSimpleGraph.Ray, Computable (fun n : ℕ ↦ (r.1 n).1) :=
  (theorem_4_2 isHighlyComputable_kleeneBoxProd connected_kleeneBoxProd infinite_kleeneBoxProd
    (by rw [ends_kleeneBoxProd_eq_one]; simp)).2.2

end Papers.arxiv_2409_03113
