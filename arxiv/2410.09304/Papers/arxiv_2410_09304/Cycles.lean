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

public import Papers.arxiv_2410_09304.Defs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Rainbow Vertex Connection Number and Lower Bounds for Edge Corona of Cycles

Formalization of Section 2.3 (Theorem 11 and the lower bounds / color-ball machinery for
Theorem 12) from Ariestha Widyastuty Bustan, A. N. M. Salman, and Pritta Etriana Putri,
*The Locating Rainbow Connection Number of the Edge Corona of a Graph with a Complete Graph*
(`arXiv:2410.09304v1`), under standard Lean axioms.

## Main declarations

* `rvc_edgeCorona_cycleGraph`: exact rainbow vertex connection number
  $\mathrm{rvc}(C_m \diamond H) = 1$ for $m \le 3$ and $\lceil m/2 \rceil$ for $m \ge 4$
  ($m \ge 2$).
* `rvc_edgeCorona_cycleGraphFin`: specialization of `rvc_edgeCorona_cycleGraph` to `Fin n`.
* `le_rvcl_edgeCorona_cycleGraph_regime1`, `le_rvcl_edgeCorona_cycleGraph_of_add_one_lt`,
  `le_rvcl_edgeCorona_cycleGraph_regime3`: exact regime-by-regime lower bounds for Theorem 12.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 2.3, Theorem 11 (`\label{rvccycle}`, lines 270--283): `rvc_edgeCorona_cycleGraph`,
  `rvc_edgeCorona_cycleGraphFin`.
* Section 2.3, Theorem 12 lower bounds (lines 298--460):
  `le_rvcl_edgeCorona_cycleGraph_regime1`, `le_rvcl_edgeCorona_cycleGraph_of_add_one_lt`,
  `le_rvcl_edgeCorona_cycleGraph_regime3`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

/-! ### 1. Cycle Graph Edges, Directed Arcs, and Simple Path Classification -/

section CycleHelpers

/-- Connectedness of `cycleGraph m` for `1 ≤ m`. -/
lemma cycleGraph_connected {m : ℕ} (hm : 1 ≤ m) : (cycleGraph m).Connected := by
  have hm1 : m - 1 + 1 = m := by omega
  exact hm1 ▸ connected_cycleGraph_add_one

/-- Forward cyclic shift on `Fin m` by `d` steps. -/
def shiftFin {m : ℕ} (u : Fin m) (d : ℕ) : Fin m :=
  ⟨(u.1 + d) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero u.neZero.ne)⟩

/-- Value formula `(shiftFin u d).1 = (u.1 + d) % m`. -/
lemma val_shiftFin {m : ℕ} (u : Fin m) (d : ℕ) : (shiftFin u d).1 = (u.1 + d) % m := rfl

@[simp] lemma shiftFin_zero {m : ℕ} (u : Fin m) : shiftFin u 0 = u := by
  ext; simp [shiftFin, Nat.mod_eq_of_lt u.2]

/-- Associativity of forward cyclic shift `shiftFin`. -/
lemma shiftFin_add {m : ℕ} (u : Fin m) (a b : ℕ) :
    shiftFin (shiftFin u a) b = shiftFin u (a + b) := by
  ext; dsimp [shiftFin]; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma shiftFin_one_eq_add_one {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    have : NeZero m := ⟨by omega⟩
    shiftFin u 1 = u + 1 := by
  have : NeZero m := ⟨by omega⟩
  ext; simp [shiftFin, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- Adjacency of `u` and `shiftFin u 1` in `cycleGraph m` (`3 ≤ m`). -/
lemma cycleGraph_adj_shiftFin_one {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    (cycleGraph m).Adj u (shiftFin u 1) := by
  have : NeZero m := ⟨by omega⟩
  rw [shiftFin_one_eq_add_one hm u]
  exact TauCeti.cycleGraph_adj_add_one hm u

/-- Adjacency in `cycleGraph m` (`3 ≤ m`) holds only between consecutive cyclic shifts. -/
lemma eq_shiftFin_one_or_eq_shiftFin_one {m : ℕ} (hm : 3 ≤ m) {u v : Fin m}
    (h : (cycleGraph m).Adj u v) : v = shiftFin u 1 ∨ u = shiftFin v 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [shiftFin_one_eq_add_one hm, shiftFin_one_eq_add_one hm]
  exact TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h

/-- Injectivity of `shiftFin · d` on `Fin m`. -/
lemma shiftFin_inj {m : ℕ} {u v : Fin m} (d : ℕ)
    (h : shiftFin u d = shiftFin v d) : u = v := by
  have hm : 0 < m := Nat.pos_of_ne_zero u.neZero.ne
  have hval : (u.1 + d) % m = (v.1 + d) % m := congrArg Fin.val h
  have hmul : (u.1 + d) / m = (v.1 + d) / m := by
    have hu := Nat.div_add_mod (u.1 + d) m
    have hv := Nat.div_add_mod (v.1 + d) m
    rcases lt_trichotomy ((u.1 + d) / m) ((v.1 + d) / m) with hlt | heq | hgt
    · have : m * ((u.1 + d) / m + 1) ≤ m * ((v.1 + d) / m) := Nat.mul_le_mul_left m hlt
      nlinarith [u.2, v.2]
    · exact heq
    · have : m * ((v.1 + d) / m + 1) ≤ m * ((u.1 + d) / m) := Nat.mul_le_mul_left m hgt
      nlinarith [u.2, v.2]
  have hu := Nat.div_add_mod (u.1 + d) m
  have hv := Nat.div_add_mod (v.1 + d) m
  rw [hmul, hval] at hu
  exact Fin.ext (by omega)

/-- Reduction of `x % m` when `x < 2 * m`. -/
lemma mod_lt_two_mul {x m : ℕ} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Canonical `i`-th cycle edge `s(i, shiftFin i 1)` of `cycleGraph m` (`3 ≤ m`). -/
def cycleEdge {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : (cycleGraph m).edgeSet :=
  ⟨s(i, shiftFin i 1), (cycleGraph m).mem_edgeSet.mpr (cycleGraph_adj_shiftFin_one hm i)⟩

/-- `cycleEdge hm` is injective on `Fin m` (`3 ≤ m`). -/
lemma cycleEdge_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (cycleEdge hm) := by
  intro i j hij
  have hsym : s(i, shiftFin i 1) = s(j, shiftFin j 1) := congrArg Subtype.val hij
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, _⟩ | ⟨hi, hj⟩
  · rfl
  · exfalso
    have h2 : (shiftFin (shiftFin i 1) 1).1 = i.1 :=
      congrArg Fin.val ((congrArg (fun x ↦ shiftFin x 1) hj).trans hi.symm)
    rw [shiftFin_add] at h2
    simp only [shiftFin] at h2
    have hi_lt := i.2
    rw [mod_lt_two_mul (by omega)] at h2
    split_ifs at h2 <;> omega

/-- `cycleEdge hm` is surjective onto `(cycleGraph m).edgeSet` (`3 ≤ m`). -/
lemma cycleEdge_surjective {m : ℕ} (hm : 3 ≤ m) :
    Function.Surjective (cycleEdge hm) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (cycleGraph m).Adj a b := (cycleGraph m).mem_edgeSet.mp he
    rcases eq_shiftFin_one_or_eq_shiftFin_one hm hab with rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨b, Subtype.ext Sym2.eq_swap⟩

/-- Canonical bijection `Fin m ≃ (cycleGraph m).edgeSet` (`3 ≤ m`). -/
noncomputable def cycleEdgeEquiv {m : ℕ} (hm : 3 ≤ m) :
    Fin m ≃ (cycleGraph m).edgeSet :=
  Equiv.ofBijective (cycleEdge hm) ⟨cycleEdge_injective hm, cycleEdge_surjective hm⟩

/-- Incidence with `cycleEdge hm i`. -/
lemma mem_cycleEdge_iff {m : ℕ} (hm : 3 ≤ m) (u i : Fin m) :
    u ∈ (cycleEdge hm i).1 ↔ u = i ∨ u = shiftFin i 1 := Sym2.mem_iff

private def arcWalk {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    (d : ℕ) → (cycleGraph m).Walk u (shiftFin u d)
  | 0 => Walk.nil.copy rfl (shiftFin_zero u).symm
  | d + 1 =>
    have hadj : (cycleGraph m).Adj (shiftFin u d) (shiftFin u (d + 1)) := by
      rw [← shiftFin_add]
      exact cycleGraph_adj_shiftFin_one hm (shiftFin u d)
    (arcWalk hm u d).concat hadj

private lemma mem_support_arcWalk {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    ∀ {d : ℕ} {z : Fin m}, z ∈ (arcWalk hm u d).support →
      ∃ j : ℕ, j ≤ d ∧ z = shiftFin u j
  | 0, z, hz => by
    simp only [arcWalk, Walk.support_copy, Walk.mem_support_nil_iff] at hz
    exact ⟨0, le_rfl, hz.trans (shiftFin_zero u).symm⟩
  | d + 1, z, hz => by
    simp only [arcWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨j, hj, rfl⟩ := mem_support_arcWalk hm u hz
      exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
    · exact ⟨d + 1, le_rfl, rfl⟩

private def embedCycleWalk {W : Type*} {m : ℕ} {H : SimpleGraph W} {u v : Fin m}
    (q : (cycleGraph m).Walk u v) : (edgeCorona (cycleGraph m) H).Walk (.inl u) (.inl v) :=
  q.map (coreEmbedding (cycleGraph m) H).toHom

private lemma mem_support_embedCycleWalk {W : Type*} {m : ℕ} {H : SimpleGraph W} {u v : Fin m}
    {q : (cycleGraph m).Walk u v} {z : Fin m ⊕ ((cycleGraph m).edgeSet × W)}
    (hz : z ∈ (embedCycleWalk (H := H) q).support) :
    ∃ w ∈ q.support, z = .inl w := by
  have hmap : (embedCycleWalk (H := H) q).support =
      q.support.map (coreEmbedding (cycleGraph m) H).toHom :=
    Walk.support_map (coreEmbedding (cycleGraph m) H).toHom q
  rw [hmap, List.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

private lemma injOn_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: l, hnd, x, hx, y, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (hnd.1 (List.mem_map.mpr ⟨y, hy, hxy.symm⟩)).elim
    · exact (hnd.1 (List.mem_map.mpr ⟨x, hx, hxy⟩)).elim
    · exact injOn_of_nodup_map hnd.2 x hx y hy hxy

private lemma walk_mem_internalVertices_iff_isPath {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hp : p.IsPath) :
    x ∈ p.internalVertices ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  cases p with
  | nil => simp
  | @cons _ w _ h q =>
    have hsup : (Walk.cons h q).support = u :: ((Walk.cons h q).internalVertices ++ [v]) := by
      simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]; congr 1
      exact (List.dropLast_append_getLast (Walk.support_ne_nil q)).symm.trans
        (by rw [q.getLast_support])
    have hnodup : (u :: ((Walk.cons h q).internalVertices ++ [v])).Nodup := hsup ▸ hp.support_nodup
    rw [List.nodup_cons] at hnodup
    have hnodup2 := List.nodup_append.mp hnodup.2
    refine ⟨fun hx ↦ ⟨hsup ▸ List.mem_cons_of_mem u (List.mem_append_left [v] hx), ?_, ?_⟩,
      fun ⟨hx, hxu, hxv⟩ ↦ ?_⟩
    · rintro rfl; exact hnodup.1 (List.mem_append_left [v] hx)
    · rintro rfl; exact hnodup2.2.2 x hx x (List.mem_singleton.mpr rfl) rfl
    · rw [hsup, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      exact (hx.resolve_left hxu).resolve_right hxv

private lemma mod_ne_of_diff_lt_two_mul {a b r : ℕ} (hne : a ≠ b)
    (hnot_r : a + r ≠ b ∧ b + r ≠ a) (hlt : a < b + 2 * r ∧ b < a + 2 * r) :
    a % r ≠ b % r := by
  intro hmod
  have ha := Nat.div_add_mod a r
  have hb := Nat.div_add_mod b r
  rcases lt_trichotomy (a / r) (b / r) with hlt_q | heq_q | hgt_q
  · by_cases h1 : b / r = a / r + 1
    · rw [h1, ← hmod, Nat.mul_add, mul_one] at hb
      omega
    · have hq2 : a / r + 2 ≤ b / r := by omega
      have hmul : r * (a / r + 2) ≤ r * (b / r) := Nat.mul_le_mul_left r hq2
      nlinarith
  · rw [heq_q, hmod] at ha
    omega
  · by_cases h1 : a / r = b / r + 1
    · rw [h1, hmod, Nat.mul_add, mul_one] at ha
      omega
    · have hq2 : b / r + 2 ≤ a / r := by omega
      have hmul : r * (b / r + 2) ≤ r * (a / r) := Nat.mul_le_mul_left r hq2
      nlinarith

private lemma injOn_mod_half_ceil_arc {m : ℕ} (hm : 4 ≤ m) (u : Fin m) {L : ℕ}
    (hL : L ≤ m / 2) :
    Set.InjOn (fun z : Fin m ↦ z.1 % ((m + 1) / 2))
      {z : Fin m | ∃ j : ℕ, j < L ∧ z = shiftFin u j} := by
  let r := (m + 1) / 2
  rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ hmod
  suffices j₁ = j₂ by subst this; rfl
  by_contra hj_ne
  have hu_lt := u.2
  have hj₁_lt : j₁ < m := by omega
  have hj₂_lt : j₂ < m := by omega
  change (u.1 + j₁) % m % r = (u.1 + j₂) % m % r at hmod
  have hm1 := mod_lt_two_mul (x := u.1 + j₁) (m := m) (by omega)
  have hm2 := mod_lt_two_mul (x := u.1 + j₂) (m := m) (by omega)
  conv_lhs at hmod => arg 1; rw [hm1]
  conv_rhs at hmod => arg 1; rw [hm2]
  dsimp only [r] at hmod
  split_ifs at hmod with hc₁ hc₂ hc₂
  · exact mod_ne_of_diff_lt_two_mul (by omega) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hmod
  · exact mod_ne_of_diff_lt_two_mul (by omega) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hmod
  · exact mod_ne_of_diff_lt_two_mul (by omega) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hmod
  · exact mod_ne_of_diff_lt_two_mul (by omega) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hmod

/-- Any coloring of `edgeCorona (cycleGraph m) H` (`4 ≤ m`) whose core colors equal
`i % ((m + 1) / 2)` is a rainbow vertex coloring. -/
lemma isRainbowVertexColoring_edgeCorona_cycleGraph_of_mod {W : Type*} {m K : ℕ}
    (hm : 4 ≤ m) (hK : (m + 1) / 2 ≤ K) (H : SimpleGraph W)
    {c : Fin m ⊕ ((cycleGraph m).edgeSet × W) → Fin K}
    (hc : ∀ i : Fin m,
      c (.inl i) = ⟨i.1 % ((m + 1) / 2), Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hK⟩) :
    IsRainbowVertexColoring (edgeCorona (cycleGraph m) H) c := by
  classical
  have hm3 : 3 ≤ m := by omega
  rw [isRainbowVertexColoring_iff_of_ne_of_not_adj]
  have harc_core : ∀ u v : Fin m, u ≠ v →
      ∃ p : (edgeCorona (cycleGraph m) H).Walk (.inl u) (.inl v),
        p.IsPath ∧ IsRainbowVertexWalk p c := by
    suffices hdir : ∀ u : Fin m, ∀ d : ℕ, 1 ≤ d → d ≤ m / 2 →
        ∃ p : (edgeCorona (cycleGraph m) H).Walk (.inl u) (.inl (shiftFin u d)),
          p.IsPath ∧ IsRainbowVertexWalk p c by
      intro u v huv
      let δ := (v.1 + m - u.1) % m
      have hδ_lt : δ < m := Nat.mod_lt _ (by omega)
      have hv_eq : v = shiftFin u δ := by
        ext
        simp only [shiftFin, δ]
        rw [Nat.add_mod_mod, show u.1 + (v.1 + m - u.1) = v.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
      by_cases hδ0 : δ = 0
      · rw [hδ0, shiftFin_zero] at hv_eq; exact (huv hv_eq.symm).elim
      · by_cases hδ_le : δ ≤ m / 2
        · obtain ⟨p, hp, hr⟩ := hdir u δ (by omega) hδ_le
          exact ⟨p.copy rfl (congrArg Sum.inl hv_eq.symm), (Walk.isPath_copy _ _ _).mpr hp,
            (isRainbowVertexWalk_copy _ _ _ _).mpr hr⟩
        · let δ' := m - δ
          have hu_eq : u = shiftFin v δ' := by
            rw [hv_eq, shiftFin_add]
            ext; simp [shiftFin, δ', Nat.add_sub_of_le (le_of_lt hδ_lt), Nat.mod_eq_of_lt u.2]
          obtain ⟨p, hp, hr⟩ := hdir v δ' (by omega) (by omega)
          exact ⟨(p.copy rfl (congrArg Sum.inl hu_eq.symm)).reverse,
            ((Walk.isPath_copy _ _ _).mpr hp).reverse,
            isRainbowVertexWalk_reverse.mpr ((isRainbowVertexWalk_copy _ _ _ _).mpr hr)⟩
    intro u d hd1 hd2
    let p₀ := embedCycleWalk (H := H) (arcWalk hm3 u d)
    refine ⟨p₀.bypass, p₀.bypass_isPath,
      Walk.IsPath.isRainbowVertexWalk_of_injOn p₀.bypass_isPath fun x hx y hy hxy ↦ ?_⟩
    have hmem_core : ∀ z ∈ p₀.bypass.internalVertices,
        ∃ j : ℕ, j < d ∧ z = .inl (shiftFin u j) := by
      intro z hz
      have hsup := p₀.support_bypass_subset_support
        ((walk_mem_internalVertices_iff_isPath p₀.bypass_isPath).mp hz).1
      obtain ⟨w, hw, rfl⟩ := mem_support_embedCycleWalk hsup
      obtain ⟨j, hj_le, rfl⟩ := mem_support_arcWalk hm3 u hw
      refine ⟨j, lt_of_le_of_ne hj_le fun hjd ↦ ?_, rfl⟩
      subst hjd
      exact ((walk_mem_internalVertices_iff_isPath p₀.bypass_isPath).mp hz).2.2 rfl
    obtain ⟨j₁, hj₁, rfl⟩ := hmem_core x hx
    obtain ⟨j₂, hj₂, rfl⟩ := hmem_core y hy
    rw [hc, hc, Fin.ext_iff] at hxy
    have hval := injOn_mod_half_ceil_arc hm u (by omega : d ≤ m / 2)
      ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, rfl⟩ hxy
    exact congrArg Sum.inl hval
  have harc_core_flare : ∀ (u : Fin m) (e : (cycleGraph m).edgeSet) (w : W),
      ¬ (edgeCorona (cycleGraph m) H).Adj (.inl u) (.inr (e, w)) →
      ∃ p : (edgeCorona (cycleGraph m) H).Walk (.inl u) (.inr (e, w)),
        p.IsPath ∧ IsRainbowVertexWalk p c := by
    intro u e w hnadj
    obtain ⟨i, rfl⟩ := cycleEdge_surjective hm3 e
    let δ := (i.1 + m - u.1) % m
    have hδ_lt : δ < m := Nat.mod_lt _ (by omega)
    have hi_eq : i = shiftFin u δ := by
      ext
      simp only [shiftFin, δ]
      rw [Nat.add_mod_mod, show u.1 + (i.1 + m - u.1) = i.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    by_cases hδ0 : δ = 0
    · rw [hδ0, shiftFin_zero] at hi_eq
      exact (hnadj (edgeCorona_adj_inl_inr (H := H) (p := (cycleEdge hm3 i, w)).mpr
        ((mem_cycleEdge_iff hm3 u i).mpr (Or.inl hi_eq.symm)))).elim
    · by_cases hδ_le : δ ≤ m / 2
      · let q := (embedCycleWalk (H := H) (arcWalk hm3 u δ)).concat
          (edgeCorona_adj_inl_inr (H := H) (p := (cycleEdge hm3 i, w)).mpr
            ((mem_cycleEdge_iff hm3 (shiftFin u δ) i).mpr (Or.inl hi_eq.symm)))
        refine ⟨q.bypass, q.bypass_isPath,
          Walk.IsPath.isRainbowVertexWalk_of_injOn q.bypass_isPath fun x hx y hy hxy ↦ ?_⟩
        have hmem : ∀ z ∈ q.bypass.internalVertices,
            ∃ j : ℕ, j < δ ∧ z = .inl (shiftFin u (j + 1)) := by
          intro z hz
          have hsup := q.support_bypass_subset_support
            ((walk_mem_internalVertices_iff_isPath q.bypass_isPath).mp hz).1
          dsimp only [q] at hsup
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hsup
          obtain ⟨v, hv, rfl⟩ := mem_support_embedCycleWalk (hsup.resolve_right
            ((walk_mem_internalVertices_iff_isPath q.bypass_isPath).mp hz).2.2)
          obtain ⟨j, hj_le, rfl⟩ := mem_support_arcWalk hm3 u hv
          have hj_pos : j ≠ 0 := fun hj0 ↦
            ((walk_mem_internalVertices_iff_isPath q.bypass_isPath).mp hz).2.1 (by simp [hj0])
          exact ⟨j - 1, by omega, by congr 2; rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩
        obtain ⟨j₁, hj₁, rfl⟩ := hmem x hx
        obtain ⟨j₂, hj₂, rfl⟩ := hmem y hy
        rw [hc, hc, Fin.ext_iff] at hxy
        have hval := injOn_mod_half_ceil_arc hm (shiftFin u 1) hδ_le
          ⟨j₁, hj₁, by rw [shiftFin_add, Nat.add_comm 1 j₁]⟩
          ⟨j₂, hj₂, by rw [shiftFin_add, Nat.add_comm 1 j₂]⟩ hxy
        exact congrArg Sum.inl (by
          simpa [shiftFin_add, Nat.add_comm 1] using hval)
      · let δ' := m - δ
        have hu_eq : u = shiftFin i δ' := by
          rw [hi_eq, shiftFin_add]
          ext; simp [shiftFin, δ', Nat.add_sub_of_le (le_of_lt hδ_lt), Nat.mod_eq_of_lt u.2]
        have hδ'_ge2 : 2 ≤ δ' := by
          by_contra hlt2
          have h1 : δ' = 1 := by omega
          exact hnadj (edgeCorona_adj_inl_inr (H := H) (p := (cycleEdge hm3 i, w)).mpr
            ((mem_cycleEdge_iff hm3 u i).mpr (Or.inr (hu_eq.trans (by simp [h1])))))
        let rwalk : (edgeCorona (cycleGraph m) H).Walk
            (.inr (cycleEdge hm3 i, w)) (.inl (shiftFin (shiftFin i 1) (δ' - 1))) :=
          Walk.cons
            (edgeCorona_adj_inr_inl (H := H) (p := (cycleEdge hm3 i, w)).mpr
              ((mem_cycleEdge_iff hm3 (shiftFin i 1) i).mpr (Or.inr rfl)))
            (embedCycleWalk (H := H) (arcWalk hm3 (shiftFin i 1) (δ' - 1)))
        have hend : shiftFin (shiftFin i 1) (δ' - 1) = u := by
          rw [hu_eq, shiftFin_add, Nat.add_sub_of_le (by omega : 1 ≤ δ')]
        let q := (rwalk.copy rfl (congrArg Sum.inl hend)).reverse
        refine ⟨q.bypass, q.bypass_isPath,
          Walk.IsPath.isRainbowVertexWalk_of_injOn q.bypass_isPath fun x hx y hy hxy ↦ ?_⟩
        have hmem : ∀ z ∈ q.bypass.internalVertices,
            ∃ j : ℕ, j < δ' - 1 ∧ z = .inl (shiftFin (shiftFin i 1) j) := by
          intro z hz
          have hsup := q.support_bypass_subset_support
            ((walk_mem_internalVertices_iff_isPath q.bypass_isPath).mp hz).1
          dsimp only [q] at hsup
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hsup
          dsimp only [rwalk] at hsup
          rw [Walk.support_cons, List.mem_cons] at hsup
          obtain ⟨v, hv, rfl⟩ := mem_support_embedCycleWalk (hsup.resolve_left
            ((walk_mem_internalVertices_iff_isPath q.bypass_isPath).mp hz).2.2)
          obtain ⟨j, hj_le, rfl⟩ := mem_support_arcWalk hm3 (shiftFin i 1) hv
          refine ⟨j, lt_of_le_of_ne hj_le fun hjd ↦ ?_, rfl⟩
          subst hjd
          exact ((walk_mem_internalVertices_iff_isPath q.bypass_isPath).mp hz).2.1
            (congrArg Sum.inl hend)
        obtain ⟨j₁, hj₁, rfl⟩ := hmem x hx
        obtain ⟨j₂, hj₂, rfl⟩ := hmem y hy
        rw [hc, hc, Fin.ext_iff] at hxy
        have hval := injOn_mod_half_ceil_arc hm (shiftFin i 1) (by omega : δ' - 1 ≤ m / 2)
          ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, rfl⟩ hxy
        exact congrArg Sum.inl hval
  intro x y hxy hnadj
  cases x with
  | inl u =>
    cases y with
    | inl v => exact harc_core u v fun h ↦ hxy (congrArg Sum.inl h)
    | inr ew => exact harc_core_flare u ew.1 ew.2 hnadj
  | inr ew =>
    cases y with
    | inl v =>
      obtain ⟨p, hp, hr⟩ := harc_core_flare v ew.1 ew.2 fun h ↦ hnadj h.symm
      exact ⟨p.reverse, hp.reverse, isRainbowVertexWalk_reverse.mpr hr⟩
    | inr ew₂ =>
      rcases ew with ⟨e₁, w₁⟩; rcases ew₂ with ⟨e₂, w₂⟩
      obtain ⟨i, rfl⟩ := cycleEdge_surjective hm3 e₁
      obtain ⟨j, rfl⟩ := cycleEdge_surjective hm3 e₂
      by_cases hij : i = j
      · subst hij
        let p : (edgeCorona (cycleGraph m) H).Walk
            (.inr (cycleEdge hm3 i, w₁)) (.inr (cycleEdge hm3 i, w₂)) :=
          Walk.cons
            (edgeCorona_adj_inr_inl (H := H) (p := (cycleEdge hm3 i, w₁)).mpr
              ((mem_cycleEdge_iff hm3 i i).mpr (Or.inl rfl)))
            (Walk.cons (edgeCorona_adj_inl_inr (H := H) (p := (cycleEdge hm3 i, w₂)).mpr
              ((mem_cycleEdge_iff hm3 i i).mpr (Or.inl rfl))) Walk.nil)
        exact ⟨p, by
          simp only [p, Walk.cons_isPath_iff, Walk.IsPath.nil, Walk.support_cons,
            Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Sum.inl_ne_inr,
            Sum.inr_ne_inl, not_false_eq_true, and_self, hxy],
          isRainbowVertexWalk_of_length_le_two (by simp [p]) c⟩
      · have hdir : ∀ a b : Fin m, a ≠ b → ∀ wa wb : W, ∀ δ : ℕ, 1 ≤ δ → δ ≤ m / 2 →
            b = shiftFin a δ →
            ∃ p : (edgeCorona (cycleGraph m) H).Walk
              (.inr (cycleEdge hm3 a, wa)) (.inr (cycleEdge hm3 b, wb)),
              p.IsPath ∧ IsRainbowVertexWalk p c := by
          intro a b _ wa wb δ hδ1 hδ2 hb
          let p₀ := Walk.cons
            (edgeCorona_adj_inr_inl (H := H) (p := (cycleEdge hm3 a, wa)).mpr
              ((mem_cycleEdge_iff hm3 (shiftFin a 1) a).mpr (Or.inr rfl)))
            ((embedCycleWalk (H := H) (arcWalk hm3 (shiftFin a 1) (δ - 1))).concat
              (edgeCorona_adj_inl_inr (H := H) (p := (cycleEdge hm3 b, wb)).mpr
                ((mem_cycleEdge_iff hm3 (shiftFin (shiftFin a 1) (δ - 1)) b).mpr (Or.inl (by
                  rw [hb, shiftFin_add, Nat.add_sub_of_le (by omega : 1 ≤ δ)])))))
          refine ⟨p₀.bypass, p₀.bypass_isPath,
            Walk.IsPath.isRainbowVertexWalk_of_injOn p₀.bypass_isPath fun x hx y hy hxy ↦ ?_⟩
          have hmem : ∀ z ∈ p₀.bypass.internalVertices,
              ∃ t : ℕ, t < δ ∧ z = .inl (shiftFin (shiftFin a 1) t) := by
            intro z hz
            have hsup := p₀.support_bypass_subset_support
              ((walk_mem_internalVertices_iff_isPath p₀.bypass_isPath).mp hz).1
            dsimp only [p₀] at hsup
            rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
              List.mem_singleton] at hsup
            have h1 := hsup.resolve_left
              ((walk_mem_internalVertices_iff_isPath p₀.bypass_isPath).mp hz).2.1
            obtain ⟨v, hv, rfl⟩ := mem_support_embedCycleWalk (h1.resolve_right
              ((walk_mem_internalVertices_iff_isPath p₀.bypass_isPath).mp hz).2.2)
            obtain ⟨t, ht_le, rfl⟩ := mem_support_arcWalk hm3 (shiftFin a 1) hv
            exact ⟨t, by omega, rfl⟩
          obtain ⟨t₁, ht₁, rfl⟩ := hmem x hx
          obtain ⟨t₂, ht₂, rfl⟩ := hmem y hy
          rw [hc, hc, Fin.ext_iff] at hxy
          have hval := injOn_mod_half_ceil_arc hm (shiftFin a 1) hδ2
            ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ hxy
          exact congrArg Sum.inl hval
        let δ := (j.1 + m - i.1) % m
        have hδ_lt : δ < m := Nat.mod_lt _ (by omega)
        have hj_eq : j = shiftFin i δ := by
          ext
          simp only [shiftFin, δ]
          rw [Nat.add_mod_mod, show i.1 + (j.1 + m - i.1) = j.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        by_cases hδ0 : δ = 0
        · rw [hδ0, shiftFin_zero] at hj_eq; exact (hij hj_eq.symm).elim
        · by_cases hδ_le : δ ≤ m / 2
          · exact hdir i j hij w₁ w₂ δ (by omega) hδ_le hj_eq
          · let δ' := m - δ
            have hi_eq : i = shiftFin j δ' := by
              rw [hj_eq, shiftFin_add]
              ext; simp [shiftFin, δ', Nat.add_sub_of_le (le_of_lt hδ_lt), Nat.mod_eq_of_lt i.2]
            obtain ⟨p, hp, hr⟩ := hdir j i (Ne.symm hij) w₂ w₁ δ' (by omega) (by omega) hi_eq
            exact ⟨p.reverse, hp.reverse, isRainbowVertexWalk_reverse.mpr hr⟩

private lemma isPath_cycleGraph_support {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (q : (cycleGraph m).Walk a b) (hq : q.IsPath) :
    ∃ d : ℕ, d < m ∧
      ((b = shiftFin a d ∧
          q.support = (List.range (d + 1)).map (fun t ↦ shiftFin a t)) ∨
       (a = shiftFin b d ∧
          q.support = ((List.range (d + 1)).map (fun t ↦ shiftFin b t)).reverse)) := by
  induction q with
  | nil =>
    exact ⟨0, by omega, Or.inl ⟨(shiftFin_zero _).symm, by simp⟩⟩
  | @cons u v b hadj q' ih =>
    rw [Walk.cons_isPath_iff] at hq
    obtain ⟨hq', hu_not_mem⟩ := hq
    obtain ⟨d', hd'_lt, hcases⟩ := ih hq'
    rcases eq_shiftFin_one_or_eq_shiftFin_one hm hadj with hv | hu
    · subst hv
      rcases hcases with ⟨rfl, hsup⟩ | ⟨hv_eq, hsup⟩
      · have hd1_lt : d' + 1 < m := by
          by_contra hge
          have hdm : d' + 1 = m := by omega
          apply hu_not_mem
          rw [hsup, List.mem_map]
          refine ⟨d', List.mem_range.mpr (by omega), ?_⟩
          rw [shiftFin_add]
          ext; simp [shiftFin, Nat.add_comm 1 d', hdm, Nat.mod_eq_of_lt u.2]
        refine ⟨d' + 1, hd1_lt, Or.inl ⟨?_, ?_⟩⟩
        · rw [shiftFin_add, Nat.add_comm 1 d']
        · rw [Walk.support_cons, hsup]
          conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp [Function.comp_def, shiftFin_add, Nat.add_comm 1]
      · have hd0 : d' = 0 := by
          by_contra hne0
          apply hu_not_mem
          rw [hsup, List.mem_reverse, List.mem_map]
          refine ⟨d' - 1, List.mem_range.mpr (by omega), ?_⟩
          refine shiftFin_inj 1 ?_
          rw [hv_eq, shiftFin_add, Nat.sub_add_cancel (by omega : 1 ≤ d')]
        subst hd0
        simp only [shiftFin_zero] at hv_eq hsup
        refine ⟨1, by omega, Or.inl ⟨hv_eq.symm, ?_⟩⟩
        rw [Walk.support_cons, hsup, ← hv_eq, List.range_succ, List.range_succ, List.range_zero]
        simp
    · subst hu
      rcases hcases with ⟨rfl, hsup⟩ | ⟨hv_eq, hsup⟩
      · have hd0 : d' = 0 := by
          by_contra hne0
          apply hu_not_mem
          rw [hsup, List.mem_map]
          refine ⟨1, List.mem_range.mpr (by omega), ?_⟩
          simp
        subst hd0
        simp only [shiftFin_zero] at hsup ⊢
        refine ⟨1, by omega, Or.inr ⟨rfl, ?_⟩⟩
        rw [Walk.support_cons, hsup]
        simp [List.range_succ]
      · have hd1_lt : d' + 1 < m := by
          by_contra hge
          have hdm : d' + 1 = m := by omega
          apply hu_not_mem
          rw [hsup, List.mem_reverse, List.mem_map]
          refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
          rw [hv_eq, shiftFin_add, shiftFin_zero]
          ext; simp [shiftFin, hdm, Nat.mod_eq_of_lt b.2]
        refine ⟨d' + 1, hd1_lt, Or.inr ⟨?_, ?_⟩⟩
        · rw [hv_eq, shiftFin_add]
        · rw [Walk.support_cons, hsup]
          conv_rhs => rw [List.range_succ, List.map_append, List.reverse_append,
            List.map_singleton, List.reverse_singleton, List.singleton_append]
          simp [hv_eq, shiftFin_add]

end CycleHelpers

/-! ### 2. Rainbow Vertex Connection Number of `C_m ⋄ H` (Theorem 11) -/

section RvcCycle

private lemma rvc_edgeCorona_cycleGraph_three {W : Type*} [Finite W] (H : SimpleGraph W) :
    rvc (edgeCorona (cycleGraph 3) H) = 1 := by
  have hconn := edgeCorona_connected (cycleGraph_connected (by omega : 1 ≤ 3)) H
  refine le_antisymm ?_ (Connected.one_le_rvc hconn)
  refine rvc_le_of_hasRainbowVertexColoring ⟨le_rfl, fun _ ↦ (0 : Fin 1), ?_⟩
  rw [isRainbowVertexColoring_iff_of_ne_of_not_adj]
  intro x y hxy hnadj
  have hshare : ∀ e₁ e₂ : (cycleGraph 3).edgeSet, ∃ u : Fin 3, u ∈ e₁.1 ∧ u ∈ e₂.1 := by
    intro e₁ e₂
    obtain ⟨i, rfl⟩ := cycleEdge_surjective (by omega : 3 ≤ 3) e₁
    obtain ⟨j, rfl⟩ := cycleEdge_surjective (by omega : 3 ≤ 3) e₂
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨i, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · by_cases hij1 : j = shiftFin i 1
      · subst hij1; exact ⟨shiftFin i 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · refine ⟨i, Sym2.mem_mk_left _ _, ?_⟩
        rw [mem_cycleEdge_iff (by omega : 3 ≤ 3)]
        right
        ext
        have hi := i.2; have hj := j.2
        have h1 : j.1 ≠ (i.1 + 1) % 3 := fun h ↦ hij1 (Fin.ext h)
        have h2 : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [shiftFin]
        omega
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exfalso; apply hnadj; rw [edgeCorona_adj_inl_inl, cycleGraph_three_eq_top, top_adj]
      exact fun huv ↦ hxy (congrArg Sum.inl huv)
    | inr ew =>
      rcases ew with ⟨e, w⟩
      obtain ⟨j, rfl⟩ := cycleEdge_surjective (by omega : 3 ≤ 3) e
      have huj : u ≠ j := fun huv ↦ hnadj (edgeCorona_adj_inl_inr.mpr (huv ▸ Sym2.mem_mk_left _ _))
      have hadj_uj : (cycleGraph 3).Adj u j := by
        rw [cycleGraph_three_eq_top, top_adj]; exact huj
      let p : (edgeCorona (cycleGraph 3) H).Walk
          (.inl u) (.inr (cycleEdge (by omega : 3 ≤ 3) j, w)) :=
        Walk.cons (edgeCorona_adj_inl_inl.mpr hadj_uj)
          (Walk.cons (edgeCorona_adj_inl_inr (H := H) (p := (cycleEdge (by omega : 3 ≤ 3) j, w)).mpr
            (Sym2.mem_mk_left j (shiftFin j 1))) Walk.nil)
      exact ⟨p, by
        simp only [p, Walk.cons_isPath_iff, Walk.IsPath.nil, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Sum.inl_ne_inr,
          Sum.inl.injEq, not_false_eq_true, and_self, huj],
        isRainbowVertexWalk_of_length_le_two (by simp [p]) _⟩
  | inr ew =>
    cases y with
    | inl v =>
      rcases ew with ⟨e, w⟩
      obtain ⟨i, rfl⟩ := cycleEdge_surjective (by omega : 3 ≤ 3) e
      have hiv : i ≠ v := fun huv ↦ hnadj (edgeCorona_adj_inr_inl.mpr (huv ▸ Sym2.mem_mk_left _ _))
      have hadj_iv : (cycleGraph 3).Adj i v := by
        rw [cycleGraph_three_eq_top, top_adj]; exact hiv
      let p : (edgeCorona (cycleGraph 3) H).Walk
          (.inr (cycleEdge (by omega : 3 ≤ 3) i, w)) (.inl v) :=
        Walk.cons
          (edgeCorona_adj_inr_inl (H := H) (p := (cycleEdge (by omega : 3 ≤ 3) i, w)).mpr
            (Sym2.mem_mk_left i (shiftFin i 1)))
          (Walk.cons (edgeCorona_adj_inl_inl.mpr hadj_iv) Walk.nil)
      exact ⟨p, by
        simp only [p, Walk.cons_isPath_iff, Walk.IsPath.nil, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
          Sum.inr_ne_inl, Sum.inl.injEq, not_false_eq_true, and_self, hiv],
        isRainbowVertexWalk_of_length_le_two (by simp [p]) _⟩
    | inr ew₂ =>
      obtain ⟨u, hu₁, hu₂⟩ := hshare ew.1 ew₂.1
      let p : (edgeCorona (cycleGraph 3) H).Walk (.inr ew) (.inr ew₂) :=
        Walk.cons (edgeCorona_adj_inr_inl (H := H) (p := ew).mpr hu₁)
          (Walk.cons (edgeCorona_adj_inl_inr (H := H) (p := ew₂).mpr hu₂) Walk.nil)
      exact ⟨p, by
        simp only [p, Walk.cons_isPath_iff, Walk.IsPath.nil, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Sum.inl_ne_inr,
          Sum.inr_ne_inl, not_false_eq_true, and_self, hxy],
        isRainbowVertexWalk_of_length_le_two (by simp [p]) _⟩

private lemma exists_core_path_between_flares {W : Type*} {m : ℕ}
    {H : SimpleGraph W} {e₁ e₂ : (cycleGraph m).edgeSet} (he : e₁ ≠ e₂) {w₁ w₂ : W}
    (p : (edgeCorona (cycleGraph m) H).Walk (.inr (e₁, w₁)) (.inr (e₂, w₂))) (hp : p.IsPath) :
    ∃ a b : Fin m, a ∈ e₁.1 ∧ b ∈ e₂.1 ∧
      ∃ q : (cycleGraph m).Walk a b, q.IsPath ∧
        ∀ z ∈ q.support, .inl z ∈ p.internalVertices := by
  classical
  have hexit_last : ∀ {e₀ : (cycleGraph m).edgeSet} {x y : Fin m ⊕ ((cycleGraph m).edgeSet × W)}
      (r : (edgeCorona (cycleGraph m) H).Walk x y),
      (∃ w', x = .inr (e₀, w')) → (∀ w', y ≠ .inr (e₀, w')) →
      ∃ a : Fin m, a ∈ e₀.1 ∧ .inl a ∈ r.support := by
    intro e₀ x y r hx hy
    induction r with
    | nil =>
      rcases hx with ⟨w', rfl⟩
      exact (hy w' rfl).elim
    | @cons x' y' z hxy r' ih =>
      rcases hx with ⟨w', rfl⟩
      cases y' with
      | inl a =>
        exact ⟨a, edgeCorona_adj_inr_inl.mp hxy,
          List.mem_cons_of_mem _ (Walk.start_mem_support r')⟩
      | inr ew' =>
        rcases ew' with ⟨e', w''⟩
        have he' : e₀ = e' := (edgeCorona_adj_inr_inr.mp hxy).1
        subst he'
        obtain ⟨a, ha, hmem⟩ := ih ⟨w'', rfl⟩ hy
        exact ⟨a, ha, List.mem_cons_of_mem _ hmem⟩
  obtain ⟨a, ha, ha_sup⟩ :=
    hexit_last p ⟨w₁, rfl⟩ fun w' h ↦ he (congrArg Prod.fst (Sum.inr.inj h)).symm
  let r_from_a := p.dropUntil (.inl a) ha_sup
  have hr_from_a_path : r_from_a.IsPath := hp.dropUntil ha_sup
  obtain ⟨b, hb, hb_rev⟩ := hexit_last r_from_a.reverse ⟨w₂, rfl⟩ fun _ h ↦ by cases h
  rw [Walk.support_reverse, List.mem_reverse] at hb_rev
  let p' := r_from_a.takeUntil (.inl b) hb_rev
  have hp'_path : p'.IsPath := hr_from_a_path.takeUntil hb_rev
  obtain ⟨q, hq_path, hq_int⟩ := exists_core_isPath_mem_internalVertices hp'_path
  refine ⟨a, b, ha, hb, q, hq_path, fun z hz ↦ ?_⟩
  have hmem_p' : .inl z ∈ p'.support := by
    by_cases hza : z = a
    · subst hza; exact Walk.start_mem_support p'
    · by_cases hzb : z = b
      · subst hzb; exact Walk.end_mem_support p'
      · have hz_int := (walk_mem_internalVertices_iff_isPath hq_path).mpr ⟨hz, hza, hzb⟩
        exact ((walk_mem_internalVertices_iff_isPath hp'_path).mp (hq_int z hz_int)).1
  have hmem_p : .inl z ∈ p.support :=
    p.support_dropUntil_subset_support ha_sup
      (Walk.support_takeUntil_subset_support r_from_a hb_rev hmem_p')
  exact (walk_mem_internalVertices_iff_isPath hp).mpr ⟨hmem_p, by simp, by simp⟩

private lemma le_rvc_edgeCorona_cycleGraph_of_four_le {W : Type*} [Fintype W] {m : ℕ}
    (hm : 4 ≤ m) (hn : 2 ≤ Fintype.card W) (H : SimpleGraph W) :
    (m + 1) / 2 ≤ rvc (edgeCorona (cycleGraph m) H) := by
  classical
  have hm3 : 3 ≤ m := by omega
  have hconn := edgeCorona_connected (cycleGraph_connected (by omega : 1 ≤ m)) H
  rw [Connected.le_rvc_iff hconn]
  intro k ⟨hk1, c, hc⟩
  by_contra hlt
  let r := (m + 1) / 2
  let s := m / 2
  have hs2 : 2 ≤ s := by omega
  have hks : k ≤ s := by omega
  have hw0_pos : 0 < Fintype.card W := by omega
  let w₀ : W := (Fintype.card_pos_iff.mp hw0_pos).some
  have harc : ∀ i : Fin m,
      ∃ a b : Fin m, (a = i ∨ a = shiftFin i 1) ∧
        (b = shiftFin i s ∨ b = shiftFin (shiftFin i s) 1) ∧
        ∃ q : (cycleGraph m).Walk a b, q.IsPath ∧
          (q.support.map (c ∘ Sum.inl)).Nodup ∧ q.support.length ≤ k := by
    intro i
    let e₁ := cycleEdge hm3 i
    let e₂ := cycleEdge hm3 (shiftFin i s)
    have he12 : e₁ ≠ e₂ := fun heq ↦ by
      have hi_eq := cycleEdge_injective hm3 heq
      have hval : i.1 = (shiftFin i s).1 := congrArg Fin.val hi_eq
      simp only [shiftFin] at hval
      have hi_lt := i.2
      rw [mod_lt_two_mul (by omega)] at hval
      split_ifs at hval <;> omega
    obtain ⟨p, hp, hrp⟩ := hc (.inr (e₁, w₀)) (.inr (e₂, w₀))
    obtain ⟨a, b, ha, hb, q, hq, hq_sub⟩ := exists_core_path_between_flares he12 p hp
    have hq_nodup : (q.support.map (c ∘ Sum.inl)).Nodup := by
      have hnodup_p : p.internalVertices.Nodup :=
        hp.support_nodup.tail.sublist (List.dropLast_sublist _)
      rw [isRainbowVertexWalk_iff, List.nodup_map_iff_inj_on hnodup_p] at hrp
      rw [List.nodup_map_iff_inj_on hq.support_nodup]
      exact fun x hx y hy hxy ↦
        Sum.inl.inj (hrp (.inl x) (hq_sub x hx) (.inl y) (hq_sub y hy) hxy)
    have hlen_le : q.support.length ≤ k := by
      simpa using hq_nodup.length_le_card
    exact ⟨a, b, (mem_cycleEdge_iff hm3 a i).mp ha,
      (mem_cycleEdge_iff hm3 b (shiftFin i s)).mp hb, q, hq, hq_nodup, hlen_le⟩
  have hsh_eq : ∀ (u : Fin m) {d₁ d₂ : ℕ}, d₁ < m → d₂ < m →
      shiftFin u d₁ = shiftFin u d₂ → d₁ = d₂ := by
    intro u d₁ d₂ hd1 hd2 h
    have hv : (u.1 + d₁) % m = (u.1 + d₂) % m := congrArg Fin.val h
    have hu := u.2
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
    split_ifs at hv <;> omega
  have hpath_arc : ∀ (i a b : Fin m), (a = i ∨ a = shiftFin i 1) →
      (b = shiftFin i s ∨ b = shiftFin (shiftFin i s) 1) →
      ∀ (q : (cycleGraph m).Walk a b), q.IsPath → q.support.length ≤ s →
      q.support.length = s ∧
        (m = 2 * s + 1 → q.support = (List.range s).map (fun t ↦ shiftFin (shiftFin i 1) t)) := by
    intro i a b ha hb q hq hlen_le
    obtain ⟨d, hd_lt, hcases⟩ := isPath_cycleGraph_support hm3 q hq
    have hd_le : d + 1 ≤ s := by
      rcases hcases with ⟨_, hsup⟩ | ⟨_, hsup⟩ <;> rw [hsup] at hlen_le <;> simp at hlen_le <;>
        omega
    rcases hcases with ⟨hb_eq, hsup⟩ | ⟨ha_eq, hsup⟩
    · rcases ha with ha | ha
      · exfalso
        rw [ha] at hb_eq
        rcases hb with hb | hb
        · have := hsh_eq i hd_lt (by omega : s < m) (hb_eq.symm.trans hb); omega
        · rw [shiftFin_add] at hb
          have := hsh_eq i hd_lt (by omega : s + 1 < m) (hb_eq.symm.trans hb); omega
      · have hd_eq : d + 1 = s := by
          rw [ha, shiftFin_add] at hb_eq
          rcases hb with hb | hb
          · have := hsh_eq i (by omega : 1 + d < m) (by omega : s < m) (hb_eq.symm.trans hb); omega
          · rw [shiftFin_add] at hb
            have := hsh_eq i (by omega : 1 + d < m) (by omega : s + 1 < m) (hb_eq.symm.trans hb)
            omega
        rw [hsup, hd_eq]
        exact ⟨by simp, fun _ ↦ by rw [ha]⟩
    · rcases hb with hb | hb
      · exfalso
        rw [hb, shiftFin_add] at ha_eq
        rcases ha with ha | ha
        · have := hsh_eq i (by omega : s + d < m) (by omega : 0 < m)
            ((ha_eq.symm.trans ha).trans (shiftFin_zero i).symm); omega
        · have := hsh_eq i (by omega : s + d < m) (by omega : 1 < m) (ha_eq.symm.trans ha); omega
      · rw [hb, shiftFin_add, shiftFin_add, ← Nat.add_assoc] at ha_eq
        rcases ha with ha | ha
        · have hle : s + 1 + d ≤ m := by dsimp only [s] at hd_le; omega
          have hsum : s + 1 + d = m := by
            by_contra hne
            have hlt_m : s + 1 + d < m := lt_of_le_of_ne hle hne
            have := hsh_eq i hlt_m (by omega : 0 < m)
              ((ha_eq.symm.trans ha).trans (shiftFin_zero i).symm)
            omega
          have hd_eq : d + 1 = s := by dsimp only [s] at hd_le hsum; omega
          rw [hsup, hd_eq]
          refine ⟨by simp, fun hodd ↦ ?_⟩
          exfalso; dsimp only [s] at hd_eq hsum hodd; omega
        · exfalso
          have hle : s + 1 + d ≤ m := by dsimp only [s] at hd_le; omega
          rcases lt_or_eq_of_le hle with hlt_m | heq_m
          · have := hsh_eq i hlt_m (by omega : 1 < m) (ha_eq.symm.trans ha); omega
          · have hzero : shiftFin i (s + 1 + d) = shiftFin i 0 := by
              ext; simp [shiftFin, heq_m, Nat.mod_eq_of_lt i.2]
            have := hsh_eq i (by omega : 0 < m) (by omega : 1 < m)
              (hzero.symm.trans (ha_eq.symm.trans ha))
            omega
  have hk_eq_s : k = s := by
    let i₀ : Fin m := ⟨0, by omega⟩
    obtain ⟨a, b, ha, hb, q, hq, _, hlen_le⟩ := harc i₀
    have hlen_eq := (hpath_arc i₀ a b ha hb q hq (hlen_le.trans hks)).1
    omega
  have hodd : m = 2 * s + 1 := by
    dsimp only [r, s] at hlt hk_eq_s
    omega
  have hforward : ∀ i : Fin m,
      ((List.range s).map (fun t ↦ c (.inl (shiftFin (shiftFin i 1) t)))).Nodup := by
    intro i
    obtain ⟨a, b, ha, hb, q, hq, hq_nodup, hlen_le⟩ := harc i
    have hsup := (hpath_arc i a b ha hb q hq (hlen_le.trans hks)).2 hodd
    rw [hsup] at hq_nodup
    simpa [Function.comp_def] using hq_nodup
  have hshift : ∀ i : Fin m, c (.inl (shiftFin i s)) = c (.inl i) := by
    intro i
    let j : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj1 : shiftFin j 1 = i := by
      ext; simp only [shiftFin, j]
      rw [Nat.mod_add_mod, show i.1 + m - 1 + 1 = i.1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
    have hnodup_j := hforward j
    have hnodup_i := hforward i
    let L₁ := (List.range s).map (fun t ↦ c (.inl (shiftFin (shiftFin j 1) t)))
    let L₂ := (List.range s).map (fun t ↦ c (.inl (shiftFin (shiftFin i 1) t)))
    have hL₁_eq : L₁.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hnodup_j, Fintype.card_fin]
      simp [hk_eq_s]
    have hL₂_eq : L₂.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hnodup_i, Fintype.card_fin]
      simp [hk_eq_s]
    have hmem_L₂ : c (.inl i) ∈ L₂ := by
      rw [← List.mem_toFinset, hL₂_eq]
      exact Finset.mem_univ _
    rw [List.mem_map] at hmem_L₂
    obtain ⟨t, ht_rng, ht_eq⟩ := hmem_L₂
    rw [List.mem_range] at ht_rng
    by_cases ht_last : t = s - 1
    · subst ht_last
      have harg : shiftFin (shiftFin i 1) (s - 1) = shiftFin i s := by
        rw [shiftFin_add, Nat.add_comm 1 (s - 1), Nat.sub_add_cancel (by omega : 1 ≤ s)]
      rwa [harg] at ht_eq
    · exfalso
      have ht1_lt : t + 1 < s := by omega
      have harg : shiftFin (shiftFin i 1) t = shiftFin (shiftFin j 1) (t + 1) := by
        rw [hj1, shiftFin_add, Nat.add_comm 1 t]
      have h0_eq : 0 = t + 1 := injOn_of_nodup_map hnodup_j 0 (List.mem_range.mpr (by omega))
        (t + 1) (List.mem_range.mpr ht1_lt) (by simpa [hj1, harg] using ht_eq.symm)
      omega
  have hconst : ∀ i : Fin m, c (.inl (shiftFin i 1)) = c (.inl i) := by
    intro i
    have h2s : c (.inl (shiftFin (shiftFin (shiftFin i 1) s) s)) = c (.inl (shiftFin i 1)) :=
      (hshift (shiftFin (shiftFin i 1) s)).trans (hshift (shiftFin i 1))
    have harg : shiftFin (shiftFin (shiftFin i 1) s) s = i := by
      rw [shiftFin_add, shiftFin_add]
      ext; simp [shiftFin, ← Nat.add_assoc, show 1 + s + s = m by omega, Nat.mod_eq_of_lt i.2]
    rw [harg] at h2s
    exact h2s.symm
  have hnodup0 := hforward ⟨0, by omega⟩
  have h01 : (0 : ℕ) = 1 := injOn_of_nodup_map hnodup0 0 (List.mem_range.mpr (by omega))
    1 (List.mem_range.mpr (by omega))
    (by simpa [shiftFin_add] using (hconst (shiftFin ⟨0, by omega⟩ 1)).symm)
  omega

private lemma rvc_edgeCorona_cycleGraph_two {W : Type*} [Finite W] (H : SimpleGraph W) :
    rvc (edgeCorona (cycleGraph 2) H) = 1 := by
  have hconn := edgeCorona_connected (cycleGraph_connected (by decide : 1 ≤ 2)) H
  refine le_antisymm ?_ (Connected.one_le_rvc hconn)
  refine rvc_le_of_hasRainbowVertexColoring ⟨le_rfl, fun _ ↦ (0 : Fin 1), ?_⟩
  rw [isRainbowVertexColoring_iff_of_ne_of_not_adj]
  have hadj0 : ∀ z : Fin 2 ⊕ ((cycleGraph 2).edgeSet × W), z ≠ .inl 0 →
      (edgeCorona (cycleGraph 2) H).Adj z (.inl 0) := by
    rintro (u | ⟨⟨e, he⟩, w⟩) hz
    · fin_cases u
      · exact (hz rfl).elim
      · exact edgeCorona_adj_inl_inl.mpr (by decide)
    · refine edgeCorona_adj_inr_inl.mpr ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := (cycleGraph 2).ne_of_adj ((cycleGraph 2).mem_edgeSet.mp he)
        fin_cases a <;> fin_cases b <;> simp_all
  intro x y hxy hnadj
  have hx0 : x ≠ .inl 0 := fun h ↦ hnadj (h ▸ (hadj0 y (fun hy ↦ hxy (h.trans hy.symm))).symm)
  have hy0 : y ≠ .inl 0 := fun h ↦ hnadj (h ▸ hadj0 x hx0)
  let p := Walk.cons (hadj0 x hx0) (Walk.cons (hadj0 y hy0).symm Walk.nil)
  exact ⟨p, (Walk.IsPath.nil.cons (by simp [hy0.symm])).cons (by simp [hx0, hxy]),
    isRainbowVertexWalk_of_length_le_two (by simp [p]) _⟩

/-- Exact rainbow vertex connection number of the edge corona of a cycle graph `cycleGraph m`
(`m ≥ 2`) with any finite graph `H` of order `n ≥ 2`:
`rvc (edgeCorona (cycleGraph m) H) = if m = 3 then 1 else (m + 1) / 2`. -/
theorem rvc_edgeCorona_cycleGraph {W : Type*} [Fintype W] {m : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ Fintype.card W) (H : SimpleGraph W) :
    rvc (edgeCorona (cycleGraph m) H) = if m = 3 then 1 else (m + 1) / 2 := by
  by_cases hm2 : m = 2
  · subst hm2
    simpa using rvc_edgeCorona_cycleGraph_two H
  · split_ifs with hm3
    · subst hm3; exact rvc_edgeCorona_cycleGraph_three H
    · have hm4 : 4 ≤ m := by omega
      refine le_antisymm ?_ (le_rvc_edgeCorona_cycleGraph_of_four_le hm4 hn H)
      refine rvc_le_of_hasRainbowVertexColoring ⟨by omega,
        fun x ↦ match x with
          | .inl i => ⟨i.1 % ((m + 1) / 2), Nat.mod_lt _ (by omega)⟩
          | .inr _ => ⟨0, by omega⟩, ?_⟩
      exact isRainbowVertexColoring_edgeCorona_cycleGraph_of_mod hm4 le_rfl H fun _ ↦ rfl

/-- Exact rainbow vertex connection number of `edgeCorona (cycleGraph m) H` for `H` on `Fin n`
(`m ≥ 2`, `n ≥ 2`). -/
theorem rvc_edgeCorona_cycleGraphFin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (H : SimpleGraph (Fin n)) :
    rvc (edgeCorona (cycleGraph m) H) = if m = 3 then 1 else (m + 1) / 2 := by
  simpa using rvc_edgeCorona_cycleGraph hm (by simp [hn]) H

end RvcCycle

/-! ### 3. Locating Rainbow Lower Bounds and Color-Ball Framework -/

section RvclCycleLower

/-- Backward cyclic step on `Fin m` (`3 ≤ m`). -/
def prevFin {m : ℕ} (hm : 3 ≤ m) (u : Fin m) : Fin m :=
  ⟨(u.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Value formula `(prevFin hm u).1 = (u.1 + m - 1) % m`. -/
lemma val_prevFin {m : ℕ} (hm : 3 ≤ m) (u : Fin m) : (prevFin hm u).1 = (u.1 + m - 1) % m := rfl

/-- `shiftFin (prevFin hm u) 1 = u`. -/
lemma shiftFin_prevFin {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    shiftFin (prevFin hm u) 1 = u := by
  ext
  simp only [shiftFin, prevFin]
  rw [Nat.mod_add_mod, show u.1 + m - 1 + 1 = u.1 + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt u.2]

/-- `prevFin hm (shiftFin u 1) = u`. -/
lemma prevFin_shiftFin {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    prevFin hm (shiftFin u 1) = u :=
  shiftFin_inj 1 ((shiftFin_prevFin hm (shiftFin u 1)).trans rfl)

/-- `prevFin hm u ≠ u` for `3 ≤ m`. -/
lemma prevFin_ne {m : ℕ} (hm : 3 ≤ m) (u : Fin m) : prevFin hm u ≠ u := by
  intro heq
  have hval : (shiftFin (prevFin hm u) 1).1 = (shiftFin u 1).1 := congrArg Fin.val
    (congrArg (fun x ↦ shiftFin x 1) heq)
  rw [shiftFin_prevFin] at hval
  simp only [shiftFin] at hval
  have hu := u.2
  rw [mod_lt_two_mul (by omega)] at hval
  split_ifs at hval <;> omega

/-- Incidence of `u` with `cycleEdge hm i` in terms of `prevFin hm u`. -/
lemma mem_cycleEdge_iff_prev {m : ℕ} (hm : 3 ≤ m) (u i : Fin m) :
    u ∈ (cycleEdge hm i).1 ↔ i = u ∨ i = prevFin hm u := by
  rw [mem_cycleEdge_iff hm]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (prevFin_shiftFin hm i).symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (shiftFin_prevFin hm u).symm

/-- Set of colors within extended distance `1` of `x` in `G`. -/
noncomputable def ballOneColors {V : Type*} (G : SimpleGraph V) {K : ℕ}
    (c : V → Fin K) (x : V) : Finset (Fin K) :=
  Finset.univ.filter (fun α : Fin K ↦ colorEDist G c x α ≤ 1)

/-- Definitional unfolding of `ballOneColors`. -/
lemma ballOneColors_def {V : Type*} (G : SimpleGraph V) {K : ℕ}
    (c : V → Fin K) (x : V) :
    ballOneColors G c x = Finset.univ.filter (fun α : Fin K ↦ colorEDist G c x α ≤ 1) := rfl

/-- Equal rainbow codes imply equal `ballOneColors`. -/
lemma ballOneColors_eq_of_rainbowCode_eq {V : Type*} {G : SimpleGraph V} {K : ℕ}
    {c : V → Fin K} {x y : V} (h : rainbowCode G c x = rainbowCode G c y) :
    ballOneColors G c x = ballOneColors G c y := by
  ext α
  simp only [ballOneColors, Finset.mem_filter, Finset.mem_univ, true_and]
  have hα := congrFun h α
  rw [rainbowCode_apply, rainbowCode_apply] at hα
  rw [hα]

/-- Membership in `ballOneColors G c x` iff `c x = α` or `x` has a neighbor of color `α`. -/
lemma mem_ballOneColors_iff {V : Type*} {G : SimpleGraph V} {K : ℕ}
    {c : V → Fin K} {x : V} {α : Fin K} :
    α ∈ ballOneColors G c x ↔ c x = α ∨ ∃ y : V, c y = α ∧ G.Adj x y := by
  simp only [ballOneColors, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : c x = α
  · subst hx; simp
  · simp only [hx, false_or]
    refine ⟨fun hle ↦ (colorEDist_eq_one_iff_exists_adj hx).mp
      (le_antisymm hle (one_le_colorEDist_of_ne hx)),
      fun hex ↦ ((colorEDist_eq_one_iff_exists_adj hx).mpr hex).le⟩

/-- `ballOneColors` of a flare vertex `.inr (cycleEdge hm i, k)` in `C_m ⋄ K_n`. -/
lemma ballOneColors_edgeCorona_cycleGraph_inr {m n K : ℕ} (hm : 3 ≤ m)
    {c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin K}
    {S : Fin m → Finset (Fin K)}
    (hS : ∀ i : Fin m, Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm i, k))) = S i)
    (i : Fin m) (k : Fin n) :
    ballOneColors (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c
        (.inr (cycleEdge hm i, k)) =
      S i ∪ {c (.inl i), c (.inl (shiftFin i 1))} := by
  classical
  ext α
  rw [mem_ballOneColors_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨y, rfl, hadj⟩)
    · exact Or.inl (hS i ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    · cases y with
      | inl u =>
        rcases (mem_cycleEdge_iff hm u i).mp (edgeCorona_adj_inr_inl.mp hadj) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | inr ew =>
        rcases ew with ⟨e', k'⟩
        have he' : e' = cycleEdge hm i := (edgeCorona_adj_inr_inr.mp hadj).1.symm
        subst he'
        exact Or.inl (hS i ▸ Finset.mem_image.mpr ⟨k', Finset.mem_univ k', rfl⟩)
  · rintro (hα | rfl | rfl)
    · rw [← hS i, Finset.mem_image] at hα
      obtain ⟨k', _, rfl⟩ := hα
      by_cases hkk' : k = k'
      · subst hkk'; exact Or.inl rfl
      · exact Or.inr ⟨.inr (cycleEdge hm i, k'), rfl,
          edgeCorona_adj_inr_inr.mpr ⟨rfl, hkk'⟩⟩
    · exact Or.inr ⟨.inl i, rfl, edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_left _ _)⟩
    · exact Or.inr ⟨.inl (shiftFin i 1), rfl, edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_right _ _)⟩

/-- `ballOneColors` of a core vertex `.inl u` in `C_m ⋄ K_n` when flare sets cover endpoints. -/
lemma ballOneColors_edgeCorona_cycleGraph_inl {m n K : ℕ} (hm : 3 ≤ m)
    {c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin K}
    {S : Fin m → Finset (Fin K)}
    (hS : ∀ i : Fin m, Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm i, k))) = S i)
    (hsub : ∀ i : Fin m, c (.inl i) ∈ S i ∧ c (.inl (shiftFin i 1)) ∈ S i)
    (u : Fin m) :
    ballOneColors (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c (.inl u) =
      S (prevFin hm u) ∪ S u := by
  ext α
  rw [mem_ballOneColors_iff, Finset.mem_union]
  constructor
  · rintro (rfl | ⟨y, rfl, hadj⟩)
    · exact Or.inr (hsub u).1
    · cases y with
      | inl v =>
        rcases eq_shiftFin_one_or_eq_shiftFin_one hm (edgeCorona_adj_inl_inl.mp hadj) with
          rfl | hu_eq
        · exact Or.inr (hsub u).2
        · have hv : v = prevFin hm u := by
            rw [hu_eq]; exact (prevFin_shiftFin hm v).symm
          subst hv
          exact Or.inl (hsub (prevFin hm u)).1
      | inr ew =>
        rcases ew with ⟨e, k⟩
        obtain ⟨i, rfl⟩ := cycleEdge_surjective hm e
        rcases (mem_cycleEdge_iff_prev hm u i).mp (edgeCorona_adj_inl_inr.mp hadj) with
          hi_eq | hi_eq
        · rw [hi_eq]; exact Or.inr (hS u ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        · rw [hi_eq]
          exact Or.inl (hS (prevFin hm u) ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  · rintro (hα | hα)
    · rw [← hS (prevFin hm u), Finset.mem_image] at hα
      obtain ⟨k, _, rfl⟩ := hα
      exact Or.inr ⟨.inr (cycleEdge hm (prevFin hm u), k), rfl,
        edgeCorona_adj_inl_inr.mpr ((mem_cycleEdge_iff_prev hm u (prevFin hm u)).mpr (Or.inr rfl))⟩
    · rw [← hS u, Finset.mem_image] at hα
      obtain ⟨k, _, rfl⟩ := hα
      exact Or.inr ⟨.inr (cycleEdge hm u, k), rfl,
        edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u (shiftFin u 1))⟩

/-- Lower bound `n + 1 ≤ rvcl (C_m ⋄ K_n)` for `3 ≤ m` and `2 ≤ n`. -/
lemma le_rvcl_edgeCorona_cycleGraph_regime1 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    n + 1 ≤ rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) := by
  have hconn := edgeCorona_connected (cycleGraph_connected (by omega : 1 ≤ m))
    (completeGraph (Fin n))
  let e₀ := cycleEdge hm ⟨0, by omega⟩
  let e₁ := cycleEdge hm ⟨1, by omega⟩
  have he01 : e₀ ≠ e₁ := fun heq ↦ by
    have hval := congrArg Fin.val (cycleEdge_injective hm heq)
    simp at hval
  let A : Set (Fin m ⊕ ((cycleGraph m).edgeSet × Fin n)) :=
    Set.range (flareEmbedding (cycleGraph m) (completeGraph (Fin n)) e₀)
  let B : Set (Fin m ⊕ ((cycleGraph m).edgeSet × Fin n)) :=
    Set.range (flareEmbedding (cycleGraph m) (completeGraph (Fin n)) e₁)
  refine le_rvcl_of_clique_equidistant hconn (fun hAB ↦ ?_)
    (isClique_flare_completeGraph (cycleGraph m) (Fin n) e₀)
    (isClique_flare_completeGraph (cycleGraph m) (Fin n) e₁)
    (fun _ ⟨w₁, hw₁⟩ _ ⟨w₂, hw₂⟩ z hz ↦ hw₁ ▸ hw₂ ▸ dist_edgeCorona_inr_eq_of_notMem_flare
      (cycleGraph_connected (by omega : 1 ≤ m)) e₀ w₁ w₂ fun w h ↦ hz ⟨w, h.symm⟩)
    (fun _ ⟨w₁, hw₁⟩ _ ⟨w₂, hw₂⟩ z hz ↦ hw₁ ▸ hw₂ ▸ dist_edgeCorona_inr_eq_of_notMem_flare
      (cycleGraph_connected (by omega : 1 ≤ m)) e₁ w₁ w₂ fun w h ↦ hz ⟨w, h.symm⟩)
    ((Set.ncard_range_of_injective (flareEmbedding _ _ _).injective).trans (Nat.card_fin n))
    ((Set.ncard_range_of_injective (flareEmbedding _ _ _).injective).trans (Nat.card_fin n))
  have hmem : (.inr (e₀, ⟨0, by omega⟩) : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n)) ∈ B := by
    dsimp only [B]; rw [← hAB]; exact ⟨⟨0, by omega⟩, rfl⟩
  rcases hmem with ⟨w, hw⟩
  exact he01 (congrArg Prod.fst (Sum.inr.inj hw)).symm

/-- Triangle step `colorEDist G c u γ ≤ 1 + colorEDist G c v γ` across an edge `G.Adj u v`. -/
lemma colorEDist_le_one_add_of_adj {V α : Type*} {G : SimpleGraph V}
    (c : V → α) {u v : V} (hadj : G.Adj u v) (γ : α) :
    colorEDist G c u γ ≤ 1 + colorEDist G c v γ := by
  by_cases hemp : (c ⁻¹' {γ}).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hemp
    have : Nonempty (c ⁻¹' {γ}) := ⟨⟨z₀, hz₀⟩⟩
    rw [colorEDist_def, colorEDist_def, ← iInf_subtype'', ← iInf_subtype'', ENat.add_iInf]
    refine le_iInf fun ⟨z, hz⟩ ↦ iInf_le_of_le ⟨z, hz⟩ ?_
    have h1 : G.edist u v ≤ 1 := (edist_eq_one_iff_adj.mpr hadj).le
    exact G.edist_triangle.trans (add_le_add h1 le_rfl)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [colorEDist_def, hemp]

/-- Exact distance from a flare vertex to a color `γ` omitted by that flare in `C_m ⋄ K_n`. -/
lemma colorEDist_edgeCorona_inr_of_notMem_flare {m n K : ℕ} (hm : 3 ≤ m)
    {c : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) → Fin K} (i : Fin m) (w : Fin n) {γ : Fin K}
    (hnot : ∀ k : Fin n, c (.inr (cycleEdge hm i, k)) ≠ γ) :
    colorEDist (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c
        (.inr (cycleEdge hm i, w)) γ =
      1 + min
        (colorEDist (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c (.inl i) γ)
        (colorEDist (edgeCorona (cycleGraph m) (completeGraph (Fin n))) c
          (.inl (shiftFin i 1)) γ) := by
  let G := edgeCorona (cycleGraph m) (completeGraph (Fin n))
  have hwalk_ge : ∀ {s z : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n)} (p : G.Walk s z),
      (∃ w', s = .inr (cycleEdge hm i, w')) →
      (∀ k : Fin n, z ≠ .inr (cycleEdge hm i, k)) →
      c z = γ →
      1 + min (colorEDist G c (.inl i) γ) (colorEDist G c (.inl (shiftFin i 1)) γ) ≤ p.length := by
    intro s z p
    induction p with
    | nil =>
      rintro ⟨w', rfl⟩ hz _
      exact (hz w' rfl).elim
    | @cons s' t z hst q ih =>
      rintro ⟨w', rfl⟩ hz hcz
      cases t with
      | inl u =>
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℕ∞)]
        refine add_le_add_right ?_ 1
        rcases (mem_cycleEdge_iff hm u i).mp (edgeCorona_adj_inr_inl.mp hst) with rfl | rfl
        · exact (min_le_left _ _).trans ((colorEDist_le_edist_of_eq hcz).trans (edist_le q))
        · exact (min_le_right _ _).trans ((colorEDist_le_edist_of_eq hcz).trans (edist_le q))
      | inr ew' =>
        rcases ew' with ⟨e', w''⟩
        have he' : cycleEdge hm i = e' := (edgeCorona_adj_inr_inr.mp hst).1
        subst he'
        have hlen : ((q.length : ℕ∞)) ≤ ((Walk.cons hst q).length : ℕ∞) := by
          simp [Walk.length_cons]
        exact (ih ⟨w'', rfl⟩ hz hcz).trans hlen
  refine le_antisymm ?_ ?_
  · rcases le_total (colorEDist G c (.inl i) γ) (colorEDist G c (.inl (shiftFin i 1)) γ) with
      h12 | h21
    · rw [min_eq_left h12]
      exact colorEDist_le_one_add_of_adj c (edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_left _ _)) γ
    · rw [min_eq_right h21]
      exact colorEDist_le_one_add_of_adj c (edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_right _ _)) γ
  · refine le_iInf₂ fun z hz ↦ le_iInf fun p ↦ ?_
    exact hwalk_ge p ⟨w, rfl⟩ (fun k hzk ↦ hnot k (hzk ▸ hz)) hz

/-- Lower bound `n + 2 ≤ rvcl (C_m ⋄ K_n)` whenever `4 ≤ m` and `n + 1 < m`. -/
lemma le_rvcl_edgeCorona_cycleGraph_of_add_one_lt {m n : ℕ} (hm : 4 ≤ m)
    (hlt_m : n + 1 < m) :
    n + 2 ≤ rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) := by
  classical
  have hm3 : 3 ≤ m := by omega
  let G := edgeCorona (cycleGraph m) (completeGraph (Fin n))
  have hconn : G.Connected :=
    edgeCorona_connected (cycleGraph_connected (by omega : 1 ≤ m)) (completeGraph (Fin n))
  change n + 2 ≤ rvcl G
  by_contra hlt
  obtain ⟨_, c, hc⟩ := (Connected.rvcl_le_iff hconn).mp (by omega : rvcl G ≤ n + 1)
  let C : Fin m → Finset (Fin (n + 1)) := fun i ↦
    Finset.univ.image (fun k : Fin n ↦ c (.inr (cycleEdge hm3 i, k)))
  have hinj_flare : ∀ i : Fin m,
      Function.Injective (fun k : Fin n ↦ c (.inr (cycleEdge hm3 i, k))) := by
    intro i k₁ k₂ hcol
    by_contra hne
    refine ne_color_of_dist_eq hconn hc (fun h ↦ hne (Prod.mk.inj (Sum.inr.inj h)).2)
      (fun z hzx hzy ↦ by
        by_cases hmem : ∃ w : Fin n, z = .inr (cycleEdge hm3 i, w)
        · obtain ⟨w, rfl⟩ := hmem
          have hk₁ : k₁ ≠ w := fun h ↦ hzx (by subst h; rfl)
          have hk₂ : k₂ ≠ w := fun h ↦ hzy (by subst h; rfl)
          have hd1 : G.dist (.inr (cycleEdge hm3 i, k₁)) (.inr (cycleEdge hm3 i, w)) = 1 :=
            G.dist_eq_one_iff_adj.mpr
              (edgeCorona_adj_inr_inr (p := (cycleEdge hm3 i, k₁))
                (q := (cycleEdge hm3 i, w)).mpr ⟨rfl, hk₁⟩)
          have hd2 : G.dist (.inr (cycleEdge hm3 i, k₂)) (.inr (cycleEdge hm3 i, w)) = 1 :=
            G.dist_eq_one_iff_adj.mpr
              (edgeCorona_adj_inr_inr (p := (cycleEdge hm3 i, k₂))
                (q := (cycleEdge hm3 i, w)).mpr ⟨rfl, hk₂⟩)
          exact hd1.trans hd2.symm
        · push Not at hmem
          exact dist_edgeCorona_inr_eq_of_notMem_flare
            (cycleGraph_connected (by omega : 1 ≤ m)) (cycleEdge hm3 i) k₁ k₂ hmem) hcol
  have hcard_C : ∀ i : Fin m, (C i).card = n := fun i ↦ by
    rw [Finset.card_image_of_injective _ (hinj_flare i), Finset.card_univ, Fintype.card_fin]
  have hex_miss : ∀ i : Fin m, ∃ μ : Fin (n + 1), ∀ α : Fin (n + 1), α ∈ C i ↔ α ≠ μ := by
    intro i
    have hcard_sdiff : (Finset.univ \ C i).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard_C i]
      omega
    obtain ⟨μ, hμ⟩ := Finset.card_eq_one.mp hcard_sdiff
    refine ⟨μ, fun α ↦ ?_⟩
    have hmem : α ∈ Finset.univ \ C i ↔ α = μ := by rw [hμ, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
    tauto
  choose μ hμ using hex_miss
  let inFlare : Fin m → (Fin m ⊕ ((cycleGraph m).edgeSet × Fin n)) → Prop := fun i x ↦
    x = .inl i ∨ x = .inl (shiftFin i 1) ∨ ∃ k : Fin n, x = .inr (cycleEdge hm3 i, k)
  have hadj_inFlare : ∀ {i : Fin m} {x y}, inFlare i x → inFlare i y → x ≠ y → G.Adj x y := by
    intro i x y hx hy hne
    rcases hx with rfl | rfl | ⟨k₁, rfl⟩ <;> rcases hy with rfl | rfl | ⟨k₂, rfl⟩
    · exact (hne rfl).elim
    · exact edgeCorona_adj_inl_inl.mpr (cycleGraph_adj_shiftFin_one hm3 i)
    · exact edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left _ _)
    · exact edgeCorona_adj_inl_inl.mpr (cycleGraph_adj_shiftFin_one hm3 i).symm
    · exact (hne rfl).elim
    · exact edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_right _ _)
    · exact edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_left _ _)
    · exact edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_right _ _)
    · exact edgeCorona_adj_inr_inr (p := (cycleEdge hm3 i, k₁))
        (q := (cycleEdge hm3 i, k₂)).mpr ⟨rfl, fun h ↦ hne (by cases h; rfl)⟩
  have hcore_ne_miss : ∀ i : Fin m, c (.inl i) ≠ μ i ∧ c (.inl (shiftFin i 1)) ≠ μ i := by
    have hcontra : ∀ (i u₀ : Fin m), (u₀ = i ∨ u₀ = shiftFin i 1) →
        c (.inl u₀) = μ i → False := by
      intro i u₀ hu₀ hmiss
      have hu₀_in : inFlare i (.inl u₀) := hu₀.elim (fun h ↦ Or.inl (congrArg Sum.inl h))
        (fun h ↦ Or.inr (Or.inl (congrArg Sum.inl h)))
      have hex_col : ∀ α : Fin (n + 1), ∃ z, inFlare i z ∧ c z = α := by
        intro α
        by_cases hα : α = μ i
        · subst hα; exact ⟨.inl u₀, hu₀_in, hmiss⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((hμ i α).mpr hα)
          exact ⟨.inr (cycleEdge hm3 i, k), Or.inr (Or.inr ⟨k, rfl⟩), rfl⟩
      have hall_le1 : ∀ {x}, inFlare i x → ∀ α : Fin (n + 1), colorEDist G c x α ≤ 1 := by
        intro x hx α
        obtain ⟨z, hz, rfl⟩ := hex_col α
        by_cases hxz : x = z
        · subst hxz; rw [colorEDist_self]; exact zero_le_one
        · exact (colorEDist_le_edist_of_eq rfl).trans
            ((edist_eq_one_iff_adj (G := edgeCorona (cycleGraph m) (completeGraph (Fin n)))).mpr
              (hadj_inFlare hx hz hxz)).le
      have hinj_clq : ∀ {x y}, inFlare i x → inFlare i y → c x = c y → x = y := by
        intro x y hx hy hcol
        refine hc.2 (funext fun α ↦ ?_)
        rw [rainbowCode_apply, rainbowCode_apply]
        by_cases hα : c x = α
        · subst hα; rw [colorEDist_self, hcol, colorEDist_self]
        · exact (le_antisymm (hall_le1 hx α) (one_le_colorEDist_of_ne hα)).trans
            (le_antisymm (hall_le1 hy α) (one_le_colorEDist_of_ne (hcol ▸ hα))).symm
      let v₀ := if u₀ = i then shiftFin i 1 else i
      have hv₀_in : inFlare i (.inl v₀) := by
        dsimp only [v₀]; split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      have hv₀_ne : v₀ ≠ u₀ := by
        dsimp only [v₀]; split_ifs with h
        · subst h; intro heq
          have hv : (shiftFin u₀ 1).1 = u₀.1 := congrArg Fin.val heq
          simp only [shiftFin] at hv; have hu := u₀.2; rw [mod_lt_two_mul (by omega)] at hv
          split_ifs at hv <;> omega
        · exact Ne.symm h
      have hcv_ne : c (.inl v₀) ≠ μ i := fun hcv ↦
        hv₀_ne (Sum.inl.inj (hinj_clq hv₀_in hu₀_in (hcv.trans hmiss.symm)))
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ((hμ i (c (.inl v₀))).mpr hcv_ne)
      cases hinj_clq hv₀_in (Or.inr (Or.inr ⟨k, rfl⟩)) hk.symm
    exact fun i ↦ ⟨fun h ↦ hcontra i i (Or.inl rfl) h,
      fun h ↦ hcontra i (shiftFin i 1) (Or.inr rfl) h⟩
  have hnot_flare_miss : ∀ (i : Fin m) (k : Fin n),
      c (.inr (cycleEdge hm3 i, k)) ≠ μ i := fun i k hcol ↦
    ((hμ i (μ i)).mp (hcol ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)) rfl
  have heq_edist_miss : ∀ i : Fin m,
      colorEDist G c (.inl i) (μ i) = colorEDist G c (.inl (shiftFin i 1)) (μ i) := by
    intro i
    let d₁ := colorEDist G c (.inl i) (μ i)
    let d₂ := colorEDist G c (.inl (shiftFin i 1)) (μ i)
    have h12 : d₁ ≤ 1 + d₂ := colorEDist_le_one_add_of_adj c
      (edgeCorona_adj_inl_inl.mpr (cycleGraph_adj_shiftFin_one hm3 i)) (μ i)
    have h21 : d₂ ≤ 1 + d₁ := colorEDist_le_one_add_of_adj c
      (edgeCorona_adj_inl_inl.mpr (cycleGraph_adj_shiftFin_one hm3 i).symm) (μ i)
    have hle_other : ∀ u v : Fin m, (u = i ∧ v = shiftFin i 1) ∨ (u = shiftFin i 1 ∧ v = i) →
        c (.inl u) ≠ μ i →
        colorEDist G c (.inl u) (μ i) ≤ 1 + colorEDist G c (.inl v) (μ i) →
        min (colorEDist G c (.inl u) (μ i)) (colorEDist G c (.inl v) (μ i)) =
          colorEDist G c (.inl v) (μ i) →
        colorEDist G c (.inl u) (μ i) ≤ colorEDist G c (.inl v) (μ i) := by
      intro u v huv hcu hle_uv hmin
      by_contra hlt_vu
      push Not at hlt_vu
      have hdu_eq : colorEDist G c (.inl u) (μ i) = 1 + colorEDist G c (.inl v) (μ i) :=
        le_antisymm hle_uv (by simpa [add_comm] using Order.add_one_le_of_lt hlt_vu)
      obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp ((hμ i (c (.inl u))).mpr hcu)
      let w₁ : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) := .inr (cycleEdge hm3 i, k₁)
      have hu_in : inFlare i (.inl u) := huv.imp (fun h ↦ congrArg Sum.inl h.1)
        (fun h ↦ Or.inl (congrArg Sum.inl h.1))
      have hw₁_code : rainbowCode G c (.inl u) = rainbowCode G c w₁ := by
        ext α
        rw [rainbowCode_apply, rainbowCode_apply]
        by_cases hα : α = μ i
        · subst hα
          rw [colorEDist_edgeCorona_inr_of_notMem_flare hm3 i k₁ (hnot_flare_miss i)]
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hmin]; exact hdu_eq
          · rw [min_comm] at hmin; rw [hmin]; exact hdu_eq
        · obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp ((hμ i α).mpr hα)
          by_cases hkk' : k₁ = k'
          · subst hkk'; dsimp only [w₁]; rw [hk₁, colorEDist_self, ← hk₁, colorEDist_self]
          · have hne1 : c (.inl u) ≠ c (.inr (cycleEdge hm3 i, k')) := fun h ↦
              hkk' (hinj_flare i (hk₁.trans h))
            have hne2 : c w₁ ≠ c (.inr (cycleEdge hm3 i, k')) := fun h ↦ hkk' (hinj_flare i h)
            have hz_in : inFlare i (.inr (cycleEdge hm3 i, k')) := Or.inr (Or.inr ⟨k', rfl⟩)
            exact ((colorEDist_eq_one_iff_exists_adj hne1).mpr
                ⟨_, rfl, hadj_inFlare hu_in hz_in (by simp)⟩).trans
              ((colorEDist_eq_one_iff_exists_adj hne2).mpr
                ⟨_, rfl, hadj_inFlare (Or.inr (Or.inr ⟨k₁, rfl⟩)) hz_in
                  (fun h ↦ hkk' (Prod.mk.inj (Sum.inr.inj h)).2)⟩).symm
      have heq := hc.2 hw₁_code
      dsimp only [w₁] at heq; cases heq
    exact le_antisymm
      (by rcases le_total d₁ d₂ with h | h
          · exact h
          · exact hle_other i (shiftFin i 1) (Or.inl ⟨rfl, rfl⟩) (hcore_ne_miss i).1 h12
              (min_eq_right h))
      (by rcases le_total d₂ d₁ with h | h
          · exact h
          · exact hle_other (shiftFin i 1) i (Or.inr ⟨rfl, rfl⟩) (hcore_ne_miss i).2 h21
              (min_eq_right h))
  have hpig : ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ μ i₁ = μ i₂ := by
    by_contra! hinj_μ
    have hcard_le := Fintype.card_le_of_injective μ fun a b h ↦ by_contra fun hab ↦ hinj_μ a b hab h
    simp only [Fintype.card_fin] at hcard_le; omega
  obtain ⟨i₁, i₂, hi12, hμ12⟩ := hpig
  let γ := μ i₁
  let d : Fin m → ℕ∞ := fun j ↦ colorEDist G c (.inl j) γ
  have hstep : ∀ j : Fin m,
      (μ j = γ ∧ d j = d (shiftFin j 1)) ∨ (d j ≤ 1 ∧ d (shiftFin j 1) ≤ 1) := by
    intro j
    by_cases hμj : μ j = γ
    · exact Or.inl ⟨hμj, by dsimp only [d]; rw [← hμj]; exact heq_edist_miss j⟩
    · right
      obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp ((hμ j γ).mpr (Ne.symm hμj))
      refine ⟨(colorEDist_le_edist_of_eq hk').trans
          (edist_eq_one_iff_adj.mpr (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left _ _))).le,
        (colorEDist_le_edist_of_eq hk').trans
          (edist_eq_one_iff_adj.mpr (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_right _ _))).le⟩
  have hd_eq_12 : d i₁ = d i₂ := by
    by_cases hex0 : ∃ j₀ : Fin m, d j₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hex0
      have hall_le1 : ∀ t : ℕ, d (shiftFin j₀ t) ≤ 1 := by
        intro t; induction t with
        | zero => simp [hj₀]
        | succ t ih =>
          rw [← shiftFin_add]
          rcases hstep (shiftFin j₀ t) with ⟨_, heq⟩ | ⟨_, hle⟩
          · exact heq ▸ ih
          · exact hle
      have hall_j_le1 : ∀ j : Fin m, d j ≤ 1 := by
        intro j; let δ := (j.1 + m - j₀.1) % m
        have hj_eq : j = shiftFin j₀ δ := by
          ext; simp only [shiftFin, δ]
          rw [Nat.add_mod_mod, show j₀.1 + (j.1 + m - j₀.1) = j.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        rw [hj_eq]; exact hall_le1 δ
      exact (le_antisymm (hall_j_le1 i₁) (one_le_colorEDist_of_ne (hcore_ne_miss i₁).1)).trans
        (le_antisymm (hall_j_le1 i₂) (one_le_colorEDist_of_ne (by
          dsimp only [γ]; rw [hμ12]; exact (hcore_ne_miss i₂).1))).symm
    · push Not at hex0
      have hge1 : ∀ j : Fin m, 1 ≤ d j := fun j ↦ Order.one_le_iff_ne_zero.mpr (hex0 j)
      have hsucc_eq : ∀ j : Fin m, d (shiftFin j 1) = d j := fun j ↦ by
        rcases hstep j with ⟨_, heq⟩ | ⟨h1, h2⟩
        · exact heq.symm
        · exact (le_antisymm h2 (hge1 (shiftFin j 1))).trans (le_antisymm h1 (hge1 j)).symm
      have hiter : ∀ (j : Fin m) (t : ℕ), d (shiftFin j t) = d j := fun j t ↦ by
        induction t with
        | zero => simp
        | succ t ih => rw [← shiftFin_add, hsucc_eq, ih]
      let δ := (i₂.1 + m - i₁.1) % m
      have hi2_eq : i₂ = shiftFin i₁ δ := by
        ext; simp only [shiftFin, δ]
        rw [Nat.add_mod_mod, show i₁.1 + (i₂.1 + m - i₁.1) = i₂.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₂.2]
      rw [hi2_eq]; exact (hiter i₁ δ).symm
  obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp ((hμ i₁ (c (.inl i₁))).mpr (hcore_ne_miss i₁).1)
  obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp ((hμ i₂ (c (.inl i₁))).mpr (by
    rw [← hμ12]; exact (hcore_ne_miss i₁).1))
  let w₁ : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) := .inr (cycleEdge hm3 i₁, k₁)
  let w₂ : Fin m ⊕ ((cycleGraph m).edgeSet × Fin n) := .inr (cycleEdge hm3 i₂, k₂)
  have hw12_code : rainbowCode G c w₁ = rainbowCode G c w₂ := by
    ext α
    rw [rainbowCode_apply, rainbowCode_apply]
    by_cases hα : α = γ
    · subst hα
      rw [colorEDist_edgeCorona_inr_of_notMem_flare hm3 i₁ k₁ (hnot_flare_miss i₁),
        colorEDist_edgeCorona_inr_of_notMem_flare hm3 i₂ k₂
          (fun k ↦ by dsimp only [γ]; rw [hμ12]; exact hnot_flare_miss i₂ k)]
      have he1 := heq_edist_miss i₁
      have he2 : colorEDist G c (.inl i₂) γ = colorEDist G c (.inl (shiftFin i₂ 1)) γ := by
        dsimp only [γ]; rw [hμ12]; exact heq_edist_miss i₂
      change 1 + min (d i₁) (colorEDist G c (.inl (shiftFin i₁ 1)) γ) =
        1 + min (d i₂) (colorEDist G c (.inl (shiftFin i₂ 1)) γ)
      rw [← he1, ← he2, min_self, min_self, hd_eq_12]
    · obtain ⟨k₁', _, hα1⟩ := Finset.mem_image.mp ((hμ i₁ α).mpr hα)
      obtain ⟨k₂', _, hk₂'⟩ := Finset.mem_image.mp ((hμ i₂ α).mpr (by rw [← hμ12]; exact hα))
      subst hα1
      by_cases hkk₁ : k₁ = k₁'
      · subst hkk₁; dsimp only [w₁, w₂]; rw [colorEDist_self, hk₁, ← hk₂, colorEDist_self]
      · have hne1 : c w₁ ≠ c (.inr (cycleEdge hm3 i₁, k₁')) := fun h ↦ hkk₁ (hinj_flare i₁ h)
        have hne2 : c w₂ ≠ c (.inr (cycleEdge hm3 i₁, k₁')) := fun h ↦
          hne1 (hk₁.trans (hk₂.symm.trans h))
        exact ((colorEDist_eq_one_iff_exists_adj hne1).mpr
            ⟨_, rfl, hadj_inFlare (Or.inr (Or.inr ⟨k₁, rfl⟩)) (Or.inr (Or.inr ⟨k₁', rfl⟩))
              (fun h ↦ hkk₁ (Prod.mk.inj (Sum.inr.inj h)).2)⟩).trans
          ((colorEDist_eq_one_iff_exists_adj hne2).mpr
            ⟨_, hk₂', hadj_inFlare (Or.inr (Or.inr ⟨k₂, rfl⟩)) (Or.inr (Or.inr ⟨k₂', rfl⟩))
              (fun h ↦ hne2 ((congrArg c h).trans hk₂'))⟩).symm
  exact hi12 (cycleEdge_injective hm3 (congrArg Prod.fst (Sum.inr.inj (hc.2 hw12_code))))

/-- Lower bound `(m + 1) / 2 ≤ rvcl (C_m ⋄ K_n)` for `5 ≤ m` and `2 ≤ n`. -/
lemma le_rvcl_edgeCorona_cycleGraph_regime3 {m n : ℕ} (hm : 5 ≤ m) (hn : 2 ≤ n) :
    (m + 1) / 2 ≤ rvcl (edgeCorona (cycleGraph m) (completeGraph (Fin n))) := by
  have hconn := edgeCorona_connected (cycleGraph_connected (by omega : 1 ≤ m))
    (completeGraph (Fin n))
  have hrvc := rvc_edgeCorona_cycleGraphFin (by omega : 2 ≤ m) hn (completeGraph (Fin n))
  have hm3 : m ≠ 3 := by omega
  simp only [hm3, ↓reduceIte] at hrvc
  exact hrvc ▸ rvc_le_rvcl hconn

end RvclCycleLower

end Papers.arxiv_2410_09304
