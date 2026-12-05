module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.ComparabilityPrimeGraphs

/-!
# Double-Twin Case for the Schmerl–Trotter Prime Extension Lemma

This module isolates the double-twin configuration in the Schmerl–Trotter prime extension
argument (`exists_prime_extension` in `ComparabilityPrimeDeletion.lean`).

## Main declarations

- `Papers.arxiv_2401_01954.prime_extension_double_twin`: impossibility of a vertex $z \notin U$
  acting simultaneously as a twin of $a_1 \in U \setminus \{u\}$ on $U_a \setminus \{a_1\}$ and
  as a twin of $a_2 \in U \setminus \{u\}$ ($a_2 \ne a_1$) on $U_b \setminus \{a_2\}$ when $U$
  admits no $1$- or $2$-vertex prime extension.

## Source correspondence

- Supporting order-theoretic ingredient for Section 2 (`paper.tex`,
  line 94) and Section 4.2 (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section PrimeExtensionDoubleTwin

/-- Double-twin case of the Schmerl–Trotter prime extension lemma: if $U$ ($|U| \ge 4$) admits no
$2$-vertex prime extension, then no vertex $z \notin U$ can simultaneously be a twin of $a_1$ on
$U_a \setminus \{a_1\}$ and a twin of $a_2 \ne a_1$ on $U_b \setminus \{a_2\}$ for $b_1, b_2$
agreeing with $u \in U$ on $U \setminus \{u\}$ and distinguished by $z$. -/
theorem prime_extension_double_twin {W : Type*} [Fintype W] (G : SimpleGraph W)
    (U : Set W) [DecidablePred (· ∈ U)]
    (hU4_fin : 4 ≤ (Finset.univ.filter (· ∈ U)).card)
    (hU : IsPrimeSet G U)
    (hno_ext2 : ∀ (U' : Set W) [DecidablePred (· ∈ U')],
      (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 2 →
      ¬ IsPrimeSet G U')
    (u : U) (z : W) (hzU : z ∉ U)
    (hzT : ¬ ∀ x ∈ U, x ≠ u.1 → (G.Adj z x ↔ G.Adj u.1 x))
    (a₁ a₂ b₁ b₂ : W) (Ua Ub : Set W)
    (ha₁U : a₁ ∈ U) (ha₁u : a₁ ≠ u.1) (ha₂U : a₂ ∈ U) (ha₂u : a₂ ≠ u.1)
    (hb₁T : ∀ x ∈ U, x ≠ u.1 → (G.Adj b₁ x ↔ G.Adj u.1 x))
    (hb₂T : ∀ x ∈ U, x ≠ u.1 → (G.Adj b₂ x ↔ G.Adj u.1 x))
    (hnd12 : ¬ (G.Adj z b₁ ↔ G.Adj z b₂))
    (hUa : Ua = (U \ {u.1}) ∪ {b₁}) (hUb : Ub = (U \ {u.1}) ∪ {b₂})
    (hza₁_U : ∀ v ∈ U, v ≠ a₁ → (G.Adj z v ↔ G.Adj a₁ v))
    (hza₁_Ua : ∀ v ∈ Ua, v ≠ a₁ → (G.Adj z v ↔ G.Adj a₁ v))
    (hza₂_Ub : ∀ v ∈ Ub, v ≠ a₂ → (G.Adj z v ↔ G.Adj a₂ v)) : False := by
  classical
  have hncard_W : ∀ S : Set W, S.ncard = (Finset.univ.filter (· ∈ S)).card := fun S ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  have hU4_ncard : 4 ≤ U.ncard := by
    rw [hncard_W]
    convert hU4_fin
  have hT_not_U_other : ∀ {b : W},
      (∀ x ∈ U, x ≠ u.1 → (G.Adj b x ↔ G.Adj u.1 x)) → b ∈ U → b = u.1 := by
    intro b hbT hbU
    by_contra hbu
    exact not_twins_in_primeSet (by omega) hU hbU u.2 hbu
      (fun v hvU hvb hvu ↦ (G.adj_comm v b).trans ((hbT v hvU hvu).trans (G.adj_comm u.1 v)))
  have hza₁_u : G.Adj z u.1 ↔ G.Adj a₁ u.1 := hza₁_U u.1 u.2 ha₁u.symm
  have hza₂_u : G.Adj z b₂ ↔ G.Adj a₂ u.1 := by
    have hb₂Ub : b₂ ∈ Ub := by rw [hUb]; exact Or.inr rfl
    have hb₂a₂ : b₂ ≠ a₂ := fun h ↦ ha₂u (h.symm.trans (hT_not_U_other hb₂T (h ▸ ha₂U)))
    exact (hza₂_Ub b₂ hb₂Ub hb₂a₂).trans (by simpa [adj_comm] using hb₂T a₂ ha₂U ha₂u)
  have hzb₁_u : G.Adj z b₁ ↔ G.Adj a₁ u.1 := by
    have hb₁Ua : b₁ ∈ Ua := by rw [hUa]; exact Or.inr rfl
    have hb₁a₁ : b₁ ≠ a₁ := fun h ↦ ha₁u (h.symm.trans (hT_not_U_other hb₁T (h ▸ ha₁U)))
    exact (hza₁_Ua b₁ hb₁Ua hb₁a₁).trans (by simpa [adj_comm] using hb₁T a₁ ha₁U ha₁u)
  have ha12_u_opp : ¬ (G.Adj a₁ u.1 ↔ G.Adj a₂ u.1) := fun h ↦
    hnd12 ((hzb₁_u.trans h).trans hza₂_u.symm)
  have hb₂U : b₂ ∉ U := fun h ↦ by
    have hb₂_eq : b₂ = u.1 := hT_not_U_other hb₂T h
    have h1 : G.Adj z b₂ ↔ G.Adj a₁ u.1 := hb₂_eq ▸ hza₁_u
    exact ha12_u_opp (h1.symm.trans hza₂_u)
  have hzb₂ : z ≠ b₂ := fun h ↦ hzT (h ▸ hb₂T)
  -- Consider U' = (U ∪ {z}) ∪ {b₂} of cardinality |U| + 2
  let U' : Set W := (U ∪ {z}) ∪ {b₂}
  have hU'_card : (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 2 := by
    have heq : Finset.univ.filter (· ∈ U') = insert b₂ (insert z (Finset.univ.filter (· ∈ U))) := by
      ext x; simp [U', or_left_comm]
    rw [heq, Finset.card_insert_of_notMem (by simp [hb₂U, hzb₂.symm]),
      Finset.card_insert_of_notMem (by simp [hzU])]
  have hnot_U' : ¬ IsPrimeSet G U' := hno_ext2 U' (by convert hU'_card)
  have hex_mod : ∃ M : Set U',
      IsModule (G.induce U') M ∧ Nontrivial {x : U' // x ∈ M} ∧ M ≠ Set.univ := by
    by_contra h
    push Not at h
    exact hnot_U' (fun M hM hnt ↦ h M hM hnt)
  obtain ⟨M, hM_mod, hM_nt, hM_ne_univ⟩ := hex_mod
  have hex_out : ∃ w : U', w ∉ M := by
    by_contra h
    push Not at h
    exact hM_ne_univ (Set.eq_univ_of_forall h)
  obtain ⟨w_out, hw_out⟩ := hex_out
  let M₀ : Set U := {x : U | (⟨x.1, Or.inl (Or.inl x.2)⟩ : U') ∈ M}
  have hM₀_mod : IsModule (G.induce U) M₀ := by
    intro v hv
    rcases hM_mod ⟨v.1, Or.inl (Or.inl v.2)⟩ hv with hall | hnone
    · left; intro x hx; exact hall ⟨x.1, Or.inl (Or.inl x.2)⟩ hx
    · right; intro x hx hvx; exact hnone ⟨x.1, Or.inl (Or.inl x.2)⟩ hx hvx
  let z' : U' := ⟨z, Or.inl (Or.inr rfl)⟩
  let b₂' : U' := ⟨b₂, Or.inr rfl⟩
  by_cases hM₀_nt : Nontrivial {x : U // x ∈ M₀}
  · have hM₀_univ : M₀ = Set.univ := hU M₀ hM₀_mod hM₀_nt
    have hU_in_M : ∀ (x : W) (hx : x ∈ U), (⟨x, Or.inl (Or.inl hx)⟩ : U') ∈ M := fun x hx ↦ by
      have : (⟨x, hx⟩ : U) ∈ M₀ := by rw [hM₀_univ]; trivial
      exact this
    rcases w_out.2 with (hwU | hwz) | hwb₂
    · exact hw_out (hU_in_M w_out.1 hwU)
    · have hz'_out : z' ∉ M := by
        have heq : z' = w_out := Subtype.ext (Set.mem_singleton_iff.mp hwz).symm
        rwa [heq]
      obtain ⟨⟨v₁, hv₁U, hv₁a₁, ha₁v₁⟩, ⟨v₂, hv₂U, hv₂a₁, hna₁v₂⟩⟩ :=
        not_uniform_in_primeSet (by omega) hU ha₁U
      rcases hM_mod z' hz'_out with hall | hnone
      · exact hna₁v₂ ((hza₁_U v₂ hv₂U hv₂a₁).mp
          (hall ⟨v₂, Or.inl (Or.inl hv₂U)⟩ (hU_in_M v₂ hv₂U)))
      · exact hnone ⟨v₁, Or.inl (Or.inl hv₁U)⟩
          (hU_in_M v₁ hv₁U) ((hza₁_U v₁ hv₁U hv₁a₁).mpr ha₁v₁)
    · have hb₂'_out : b₂' ∉ M := by
        have heq : b₂' = w_out := Subtype.ext (Set.mem_singleton_iff.mp hwb₂).symm
        rwa [heq]
      obtain ⟨⟨v₁, hv₁U, hv₁u, huv₁⟩, ⟨v₂, hv₂U, hv₂u, hnuv₂⟩⟩ :=
        not_uniform_in_primeSet (by omega) hU u.2
      rcases hM_mod b₂' hb₂'_out with hall | hnone
      · exact hnuv₂ ((hb₂T v₂ hv₂U hv₂u).mp
          (hall ⟨v₂, Or.inl (Or.inl hv₂U)⟩ (hU_in_M v₂ hv₂U)))
      · exact hnone ⟨v₁, Or.inl (Or.inl hv₁U)⟩
          (hU_in_M v₁ hv₁U) ((hb₂T v₁ hv₁U hv₁u).mpr huv₁)
  · have hM₀_sub : Subsingleton {x : U // x ∈ M₀} := not_nontrivial_iff_subsingleton.mp hM₀_nt
    have hU_at_most_one : ∀ {x y : W} (hxU : x ∈ U) (hyU : y ∈ U),
        (⟨x, Or.inl (Or.inl hxU)⟩ : U') ∈ M → (⟨y, Or.inl (Or.inl hyU)⟩ : U') ∈ M → x = y := by
      intro x y hxU hyU hxM hyM
      exact congrArg (fun p : {x : U // x ∈ M₀} ↦ p.1.1)
        (@Subsingleton.elim _ hM₀_sub ⟨⟨x, hxU⟩, hxM⟩ ⟨⟨y, hyU⟩, hyM⟩)
    have hunif_M : ∀ {w : U'}, w ∉ M → ∀ {m₁ m₂ : U'}, m₁ ∈ M → m₂ ∈ M →
        (G.Adj w.1 m₁.1 ↔ G.Adj w.1 m₂.1) := by
      intro w hw m₁ m₂ hm₁ hm₂
      rcases hM_mod w hw with hall | hnone
      · exact iff_of_true (hall m₁ hm₁) (hall m₂ hm₂)
      · exact iff_of_false (hnone m₁ hm₁) (hnone m₂ hm₂)
    obtain ⟨⟨m₁, hm₁M⟩, ⟨m₂, hm₂M⟩, hm₁₂⟩ := hM_nt
    have hz_or_b₂ : z' ∈ M ∨ b₂' ∈ M := by
      by_contra hneither
      push Not at hneither
      have hm₁U : m₁.1 ∈ U := by
        rcases m₁.2 with (h | h) | h
        · exact h
        · exact False.elim (hneither.1
            ((by convert hm₁M; exact Subtype.ext (Set.mem_singleton_iff.mp h).symm)))
        · exact False.elim (hneither.2
            ((by convert hm₁M; exact Subtype.ext (Set.mem_singleton_iff.mp h).symm)))
      have hm₂U : m₂.1 ∈ U := by
        rcases m₂.2 with (h | h) | h
        · exact h
        · exact False.elim (hneither.1
            ((by convert hm₂M; exact Subtype.ext (Set.mem_singleton_iff.mp h).symm)))
        · exact False.elim (hneither.2
            ((by convert hm₂M; exact Subtype.ext (Set.mem_singleton_iff.mp h).symm)))
      exact hm₁₂ (Subtype.ext (Subtype.ext (hU_at_most_one hm₁U hm₂U hm₁M hm₂M)))
    by_cases hzM : z' ∈ M
    · by_cases hb₂M : b₂' ∈ M
      · -- Both z and b₂ are in M: then a₁ and u.1 are twins in U
        exact not_twins_in_primeSet (by omega) hU ha₁U u.2 ha₁u
          fun v hvU hva₁ hvu ↦ by
            let v' : U' := ⟨v, Or.inl (Or.inl hvU)⟩
            by_cases hvM : v' ∈ M
            · have ha₁'M : (⟨a₁, Or.inl (Or.inl ha₁U)⟩ : U') ∉ M := fun h ↦
                hva₁ (hU_at_most_one hvU ha₁U hvM h)
              have hu'M : (⟨u.1, Or.inl (Or.inl u.2)⟩ : U') ∉ M := fun h ↦
                hvu (hU_at_most_one hvU u.2 hvM h)
              have h1 : G.Adj a₁ v ↔ G.Adj a₁ b₂ :=
                hunif_M ha₁'M hvM hb₂M
              have h2 : G.Adj u.1 z ↔ G.Adj u.1 v :=
                hunif_M hu'M hzM hvM
              exact (G.adj_comm v a₁).trans (h1.trans ((G.adj_comm a₁ b₂).trans
                ((hb₂T a₁ ha₁U ha₁u).trans ((G.adj_comm u.1 a₁).trans
                  (hza₁_u.symm.trans ((G.adj_comm z u.1).trans (h2.trans (G.adj_comm u.1 v))))))))
            · have hv_zb₂ : G.Adj v z ↔ G.Adj v b₂ := hunif_M hvM hzM hb₂M
              exact (G.adj_comm v a₁).trans ((hza₁_U v hvU hva₁).symm.trans
                ((G.adj_comm z v).trans (hv_zb₂.trans
                  ((G.adj_comm v b₂).trans ((hb₂T v hvU hvu).trans (G.adj_comm u.1 v))))))
      · -- z ∈ M and b₂ ∉ M: find p ∈ U with p' ∈ M
        have hex_p : ∃ p, ∃ (hpU : p ∈ U), (⟨p, Or.inl (Or.inl hpU)⟩ : U') ∈ M := by
          by_cases hm₁z : m₁ = z'
          · subst hm₁z
            rcases m₂.2 with (hm₂U | hm₂z) | hm₂b₂
            · exact ⟨m₂.1, hm₂U, hm₂M⟩
            · exact False.elim (hm₁₂
                (Subtype.ext (Subtype.ext (Set.mem_singleton_iff.mp hm₂z).symm)))
            · exact False.elim (hb₂M
                ((by convert hm₂M; exact Subtype.ext (Set.mem_singleton_iff.mp hm₂b₂).symm)))
          · rcases m₁.2 with (hm₁U | hm₁z') | hm₁b₂
            · exact ⟨m₁.1, hm₁U, hm₁M⟩
            · exact False.elim (hm₁z (Subtype.ext (Set.mem_singleton_iff.mp hm₁z')))
            · exact False.elim (hb₂M
                ((by convert hm₁M; exact Subtype.ext (Set.mem_singleton_iff.mp hm₁b₂).symm)))
        obtain ⟨p, hpU, hpM⟩ := hex_p
        by_cases hpa₁ : p = a₁
        · subst p
          have h1 : G.Adj b₂ a₁ ↔ G.Adj b₂ z := hunif_M hb₂M hpM hzM
          exact ha12_u_opp (((G.adj_comm a₁ u.1).trans ((hb₂T a₁ ha₁U ha₁u).symm.trans
            (h1.trans ((G.adj_comm b₂ z).trans hza₂_u)))))
        · by_cases hpu : p = u.1
          · subst p
            exact not_twins_in_primeSet (by omega) hU u.2 ha₁U ha₁u.symm
              fun v hvU hvu hva₁ ↦ by
                let v' : U' := ⟨v, Or.inl (Or.inl hvU)⟩
                have hvM : v' ∉ M := fun h ↦
                  hvu (hU_at_most_one hvU u.2 h hpM)
                have h1 : G.Adj v u.1 ↔ G.Adj v z := hunif_M hvM hpM hzM
                exact h1.trans
                  ((G.adj_comm v z).trans ((hza₁_U v hvU hva₁).trans (G.adj_comm a₁ v)))
          · have hu'M : (⟨u.1, Or.inl (Or.inl u.2)⟩ : U') ∉ M := fun h ↦
              hpu (hU_at_most_one hpU u.2 hpM h)
            have h1 : G.Adj u.1 p ↔ G.Adj u.1 z := hunif_M hu'M hpM hzM
            have h2 : G.Adj b₂ p ↔ G.Adj b₂ z := hunif_M hb₂M hpM hzM
            exact ha12_u_opp (hza₁_u.symm.trans ((G.adj_comm z u.1).trans
              (h1.symm.trans ((hb₂T p hpU hpu).symm.trans
                (h2.trans ((G.adj_comm b₂ z).trans hza₂_u))))))
    · -- z ∉ M, so b₂ ∈ M: find p ∈ U with p' ∈ M
      have hb₂M : b₂' ∈ M := hz_or_b₂.resolve_left hzM
      have hex_p : ∃ p, ∃ (hpU : p ∈ U), (⟨p, Or.inl (Or.inl hpU)⟩ : U') ∈ M := by
        by_cases hm₁b₂ : m₁ = b₂'
        · subst hm₁b₂
          rcases m₂.2 with (hm₂U | hm₂z) | hm₂b₂
          · exact ⟨m₂.1, hm₂U, hm₂M⟩
          · exact False.elim (hzM
              ((by convert hm₂M; exact Subtype.ext (Set.mem_singleton_iff.mp hm₂z).symm)))
          · exact False.elim (hm₁₂
              (Subtype.ext (Subtype.ext (Set.mem_singleton_iff.mp hm₂b₂).symm)))
        · rcases m₁.2 with (hm₁U | hm₁z) | hm₁b₂'
          · exact ⟨m₁.1, hm₁U, hm₁M⟩
          · exact False.elim (hzM
              ((by convert hm₁M; exact Subtype.ext (Set.mem_singleton_iff.mp hm₁z).symm)))
          · exact False.elim (hm₁b₂ (Subtype.ext (Set.mem_singleton_iff.mp hm₁b₂')))
      obtain ⟨p, hpU, hpM⟩ := hex_p
      by_cases hpu : p = u.1
      · subst p
        exact ha12_u_opp (hza₁_u.symm.trans ((hunif_M hzM hpM hb₂M).trans hza₂_u))
      · exact not_twins_in_primeSet (by omega) hU hpU u.2 hpu
          fun v hvU hvp hvu ↦ by
            let v' : U' := ⟨v, Or.inl (Or.inl hvU)⟩
            have hvM : v' ∉ M := fun h ↦
              hvp (hU_at_most_one hvU hpU h hpM)
            have h1 : G.Adj v p ↔ G.Adj v b₂ := hunif_M hvM hpM hb₂M
            exact h1.trans
              ((G.adj_comm v b₂).trans ((hb₂T v hvU hvu).trans (G.adj_comm u.1 v)))

end PrimeExtensionDoubleTwin

end Papers.arxiv_2401_01954
