module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Cartesian products of two
   $CR$ sets", arXiv:2402.09053, https://arxiv.org/abs/2402.09053v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09053.Defs

/-!
# Combinatorial Word Sets and $\mathrm{IP}_r^*$-Sets

This module proves Lemma 2.4 of Sayan Goswami's article *"Cartesian products of two
$CR$ sets"* (`arXiv:2402.09053`), showing that for any semigroup $S$, $k$-$CR$-witness radius $r$,
and nonempty finite family $F \in \mathcal{P}_f(\mathbb{N}_+ \to S)$ of cardinality at most $k$,
the combinatorial word set $\Theta(A, F)$ is an $\mathrm{IP}_r^*$-set in
$\mathcal{P}_f(\mathbb{N}_+)$. All proofs rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `thetaSet_isIPrStar`: quantitative $\mathrm{IP}_r^*$ property of $\Theta(A, F)$ for any $r$
  witnessing the $k$-$CR$ property for families of size at most $k$.
- `thetaSet_isIPrStar_crRadius`: specialization of `thetaSet_isIPrStar` to `crRadius hA k` for a
  combinatorially rich set `A`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.09053`), Section 2: `thetaSet_isIPrStar`,
`thetaSet_isIPrStar_crRadius`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_09053

private lemma combWord_cast {S α : Type*} [Semigroup S] {m m' : ℕ} (hm : m = m')
    (a : Fin (m' + 1) → S) (t : Fin m' → α) (f : α → S) :
    Semigroup.combWord m (a ∘ Fin.cast (by omega)) (t ∘ Fin.cast hm) f =
      Semigroup.combWord m' a t f := by
  subst hm
  rfl

private lemma range_comp_fin_cast {α : Type*} {m m' : ℕ} (hm : m = m') (t : Fin m' → α) :
    Set.range (t ∘ Fin.cast hm) = Set.range t := by
  subst hm
  rfl

private lemma fin_step_lt {r : ℕ+} (H : Fin r → Semigroup.NonemptyFinset ℕ+)
    (hstep : ∀ i : Fin r, ∀ hi : i.1 + 1 < r, (H i).max' < (H ⟨i.1 + 1, hi⟩).min') :
    ∀ i j : Fin r, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y := by
  intro i j hij
  have hlt_step : ∀ (d : ℕ) (hd : i.1 + 1 + d < r),
      ∀ x ∈ H i, ∀ y ∈ H ⟨i.1 + 1 + d, hd⟩, x < y := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact (Finset.max'_lt_min'_iff (H i).nonempty (H ⟨i.1 + 1, hd⟩).nonempty).mp (hstep i hd)
    | succ d ih =>
      intro hd x hx y hy
      have hd' : i.1 + 1 + d < r := by omega
      let mid : Fin r := ⟨i.1 + 1 + d, hd'⟩
      obtain ⟨z, hz⟩ := (H mid).nonempty
      have hxz : x < z := ih hd' x hx z hz
      have hzy : z < y :=
        (Finset.max'_lt_min'_iff (H mid).nonempty (H ⟨mid.1 + 1, hd⟩).nonempty).mp
          (hstep mid hd) z hz y hy
      exact lt_trans hxz hzy
  have hij_nat : i.1 < j.1 := hij
  have hj_lt : j.1 < r := j.2
  have hd : i.1 + 1 + (j.1 - i.1 - 1) < r := by omega
  have hj_eq : (⟨i.1 + 1 + (j.1 - i.1 - 1), hd⟩ : Fin r) = j :=
    Fin.ext (show i.1 + 1 + (j.1 - i.1 - 1) = j.1 by omega)
  simpa [hj_eq] using hlt_step (j.1 - i.1 - 1) hd

private def gBlock {S : Type*} [Semigroup S] (d : S) :
    (n : ℕ) → (Fin (n + 1) → ℕ+) → (ℕ+ → S) → S
  | 0, b, f => f (b 0)
  | n + 1, b, f => f (b 0) * d * gBlock d n (Fin.tail b) f

private lemma exists_prepend_gBlock {S : Type*} [Semigroup S] (d : S) :
    ∀ (u : S) (n : ℕ) (b : Fin (n + 1) → ℕ+) (_ : StrictMono b)
      (p : ℕ) (c : Fin (p + 1) → S) (s : Fin p → ℕ+) (_ : StrictMono s)
      (_ : ∀ i j, b i < s j),
      ∃ (c' : Fin (n + 1 + p + 1) → S) (s' : Fin (n + 1 + p) → ℕ+),
        StrictMono s' ∧ Set.range s' = Set.range b ∪ Set.range s ∧
        ∀ f : ℕ+ → S,
          u * gBlock d n b f * Semigroup.combWord p c s f =
            Semigroup.combWord (n + 1 + p) c' s' f
  | u, 0, b, _, p, c, s, hs, hlt => by
    have hm : 0 + 1 + p = p + 1 := by omega
    let c'' : Fin (p + 1 + 1) → S := Fin.cons u c
    let s'' : Fin (p + 1) → ℕ+ := Fin.cons (b 0) s
    have hs'' : StrictMono s'' := fun i j hij ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · exact hlt 0 j'
      · exact absurd hij (Nat.not_lt_zero _)
      · exact hs (Fin.succ_lt_succ_iff.mp hij)
    refine ⟨c'' ∘ Fin.cast (by omega), s'' ∘ Fin.cast hm,
      hs''.comp (Fin.castOrderIso hm).strictMono, ?_, fun f ↦ ?_⟩
    · rw [range_comp_fin_cast hm]
      ext x
      simp only [Set.mem_range, Set.mem_union, s'']
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr ⟨i', rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · rw [Fin.eq_zero i]
          exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    · rw [combWord_cast hm, Semigroup.combWord_succ]
      rfl
  | u, n + 1, b, hb, p, c, s, hs, hlt => by
    obtain ⟨c_ih, s_ih, hs_ih, hrange_ih, heval_ih⟩ :=
      exists_prepend_gBlock d d n (Fin.tail b) (hb.comp Fin.strictMono_succ) p c s hs
        (fun i j ↦ hlt i.succ j)
    have hm : n + 1 + 1 + p = (n + 1 + p) + 1 := by omega
    let c'' : Fin ((n + 1 + p) + 2) → S := Fin.cons u c_ih
    let s'' : Fin ((n + 1 + p) + 1) → ℕ+ := Fin.cons (b 0) s_ih
    have hs'' : StrictMono s'' := fun i j hij ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · simp only [Fin.cons_zero, Fin.cons_succ, s'']
        have hx : s_ih j' ∈ Set.range (Fin.tail b) ∪ Set.range s := hrange_ih ▸ ⟨j', rfl⟩
        exact hx.elim (fun ⟨k, hk⟩ ↦ hk ▸ hb (Fin.succ_pos k)) (fun ⟨j₀, hj₀⟩ ↦ hj₀ ▸ hlt 0 j₀)
      · exact absurd hij (Nat.not_lt_zero _)
      · exact hs_ih (Fin.succ_lt_succ_iff.mp hij)
    refine ⟨c'' ∘ Fin.cast (by omega), s'' ∘ Fin.cast hm,
      hs''.comp (Fin.castOrderIso hm).strictMono, ?_, fun f ↦ ?_⟩
    · rw [range_comp_fin_cast hm]
      ext x
      simp only [Set.mem_range, Set.mem_union, s'']
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact Or.inl ⟨0, rfl⟩
        · have hx : s_ih i' ∈ Set.range (Fin.tail b) ∪ Set.range s := hrange_ih ▸ ⟨i', rfl⟩
          exact hx.imp (fun ⟨k, hk⟩ ↦ ⟨k.succ, hk⟩) id
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · exact ⟨0, rfl⟩
          · obtain ⟨k, hk⟩ : Fin.tail b i' ∈ Set.range s_ih := hrange_ih.symm ▸ Or.inl ⟨i', rfl⟩
            exact ⟨k.succ, hk⟩
        · obtain ⟨k, hk⟩ : s j ∈ Set.range s_ih := hrange_ih.symm ▸ Or.inr ⟨j, rfl⟩
          exact ⟨k.succ, hk⟩
    · rw [combWord_cast hm, Semigroup.combWord_succ]
      change u * (f (b 0) * d * gBlock d n (Fin.tail b) f) * Semigroup.combWord p c s f =
        u * f (b 0) * Semigroup.combWord (n + 1 + p) c_ih s_ih f
      rw [mul_assoc u, mul_assoc (f (b 0) * d), mul_assoc (f (b 0)), ← mul_assoc d,
        heval_ih f, ← mul_assoc u]

private def blockSeqWord {S : Type*} [Semigroup S] {r : ℕ} (d : S)
    (α : Fin r → ℕ) (b : ∀ i : Fin r, Fin (α i + 1) → ℕ+) :
    (m : ℕ) → (Fin (m + 1) → S) → (Fin m → Fin r) → (ℕ+ → S) → S
  | 0, a, _, _ => a 0
  | m + 1, a, τ, f =>
    a 0 * gBlock d (α (τ 0)) (b (τ 0)) f *
      blockSeqWord d α b m (Fin.tail a) (Fin.tail τ) f

private lemma exists_combWord_blockSeqWord {S : Type*} [Semigroup S] {r : ℕ} (d : S)
    (α : Fin r → ℕ) (b : ∀ i : Fin r, Fin (α i + 1) → ℕ+)
    (hb : ∀ i, StrictMono (b i))
    (hord : ∀ i j : Fin r, i < j → ∀ u v, b i u < b j v) :
    ∀ (m : ℕ) (a : Fin (m + 1) → S) (τ : Fin m → Fin r) (_ : StrictMono τ),
      ∃ (p : ℕ) (c : Fin (p + 1) → S) (s : Fin p → ℕ+),
        (0 < m → 0 < p) ∧ StrictMono s ∧
        (Set.range s = ⋃ j : Fin m, Set.range (b (τ j))) ∧
        ∀ f : ℕ+ → S, blockSeqWord d α b m a τ f = Semigroup.combWord p c s f
  | 0, a, τ, _ => by
    refine ⟨0, a, Fin.elim0, fun h ↦ absurd h (lt_irrefl 0),
      Subsingleton.strictMono Fin.elim0, ?_, fun _ ↦ rfl⟩
    ext x
    simp
  | m + 1, a, τ, hτ => by
    obtain ⟨p_tl, c_tl, s_tl, _, hs_tl, hrange_tl, heval_tl⟩ :=
      exists_combWord_blockSeqWord d α b hb hord m (Fin.tail a) (Fin.tail τ)
        (hτ.comp Fin.strictMono_succ)
    have hlt : ∀ u v, b (τ 0) u < s_tl v := by
      intro u v
      have hv : s_tl v ∈ ⋃ j : Fin m, Set.range (b (Fin.tail τ j)) := hrange_tl ▸ ⟨v, rfl⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      obtain ⟨k, hk⟩ := hj
      rw [← hk]
      exact hord (τ 0) (τ j.succ) (hτ (Fin.succ_pos j)) u k
    obtain ⟨c', s', hs', hrange', heval'⟩ :=
      exists_prepend_gBlock d (a 0) (α (τ 0)) (b (τ 0)) (hb (τ 0)) p_tl c_tl s_tl hs_tl hlt
    refine ⟨α (τ 0) + 1 + p_tl, c', s', fun _ ↦ by omega, hs', ?_, fun f ↦ ?_⟩
    · rw [hrange', hrange_tl]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_range]
      constructor
      · rintro (⟨u, rfl⟩ | ⟨j, u, rfl⟩)
        · exact ⟨0, u, rfl⟩
        · exact ⟨j.succ, u, rfl⟩
      · rintro ⟨j, u, rfl⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr ⟨j', u, rfl⟩
    · simp only [blockSeqWord, heval_tl f, heval' f]

private lemma combWord_eq_blockSeqWord {S : Type*} [Semigroup S] {r : ℕ} (d : S)
    (α : Fin r → ℕ) (b : ∀ i : Fin r, Fin (α i + 1) → ℕ+)
    (g : (ℕ+ → S) → ℕ+ → S)
    (hg : ∀ f (n : ℕ+) (hn : (n : ℕ) - 1 < r),
      g f n = gBlock d (α ⟨(n : ℕ) - 1, hn⟩) (b ⟨(n : ℕ) - 1, hn⟩) f) :
    ∀ (m : ℕ) (a : Fin (m + 1) → S) (t : Fin m → ℕ+) (ht : ∀ j, (t j : ℕ) - 1 < r)
      (f : ℕ+ → S),
      Semigroup.combWord m a t (g f) =
        blockSeqWord d α b m a (fun j ↦ ⟨(t j : ℕ) - 1, ht j⟩) f
  | 0, _, _, _, _ => rfl
  | m + 1, a, t, ht, f => by
    rw [Semigroup.combWord_succ, hg f (t 0) (ht 0),
      combWord_eq_blockSeqWord d α b g hg m (Fin.tail a) (Fin.tail t) (fun j ↦ ht j.succ) f]
    rfl

/-- If $F \in \mathcal{P}_f(\mathbb{N}_+ \to S)$ has cardinality at most $k$ and
$r \in \mathbb{N}_+$ witnesses $k$-$CR$-set membership in $A \subseteq S$, then $\Theta(A, F)$ is
an $\mathrm{IP}_r^*$-set in $\mathcal{P}_f(\mathbb{N}_+)$. -/
theorem thetaSet_isIPrStar {S : Type*} [Semigroup S] {A : Set S}
    {F : Semigroup.NonemptyFinset (ℕ+ → S)} {k r : ℕ+} (hk : F.card ≤ k)
    (hr : ∀ G : Semigroup.NonemptyFinset (ℕ+ → S), G.card ≤ k →
      ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : Semigroup.IncreasingTuple m),
        (∀ i, t i ≤ r) ∧
          ∀ g ∈ (G : Finset (ℕ+ → S)), Semigroup.combWord m a t g ∈ A) :
    IsIPrStar r (thetaSet A F) := by
  classical
  rw [isIPrStar_iff]
  intro B hB
  obtain ⟨H, hstep, rfl⟩ := isIPrSet_iff.mp hB
  have hH_lt := fin_step_lt H hstep
  let d : S := F.nonempty.choose 1
  let α : Fin r → ℕ := fun i ↦ ((H i).card : ℕ) - 1
  have hcard : ∀ i : Fin r, (H i : Finset ℕ+).card = α i + 1 :=
    fun i ↦ (Nat.sub_add_cancel (H i).card.pos).symm
  let b : ∀ i : Fin r, Fin (α i + 1) → ℕ+ := fun i ↦ (H i : Finset ℕ+).orderEmbOfFin (hcard i)
  have hb_mono : ∀ i : Fin r, StrictMono (b i) :=
    fun i ↦ ((H i : Finset ℕ+).orderEmbOfFin (hcard i)).strictMono
  have hord_b : ∀ i j : Fin r, i < j → ∀ u v, b i u < b j v := fun i j hij u v ↦
    hH_lt i j hij _ (Finset.orderEmbOfFin_mem (H i : Finset ℕ+) (hcard i) u)
      _ (Finset.orderEmbOfFin_mem (H j : Finset ℕ+) (hcard j) v)
  let g : (ℕ+ → S) → ℕ+ → S := fun f n ↦
    if hn : (n : ℕ) - 1 < r then
      gBlock d (α ⟨(n : ℕ) - 1, hn⟩) (b ⟨(n : ℕ) - 1, hn⟩) f
    else d
  have hg : ∀ f (n : ℕ+) (hn : (n : ℕ) - 1 < r),
      g f n = gBlock d (α ⟨(n : ℕ) - 1, hn⟩) (b ⟨(n : ℕ) - 1, hn⟩) f := by
    intro f n hn
    dsimp only [g]
    split_ifs
    rfl
  have himg_le : (F.image g).card ≤ k :=
    Subtype.coe_le_coe.mp (Finset.card_image_le.trans hk)
  obtain ⟨m, a, t, ht_le, hmem⟩ := hr (F.image g) himg_le
  have ht_lt : ∀ j : Fin m, (t j : ℕ) - 1 < r := fun j ↦ by
    have hp : 0 < (t j : ℕ) := (t j).pos
    have hl : (t j : ℕ) ≤ r := ht_le j
    omega
  let τ : Fin m → Fin r := fun j ↦ ⟨(t j : ℕ) - 1, ht_lt j⟩
  have hτ_mono : StrictMono τ := fun j₁ j₂ hj ↦ Fin.mk_lt_mk.mpr (by
    have hp1 : 0 < (t j₁ : ℕ) := (t j₁).pos
    have hlt12 : (t j₁ : ℕ) < (t j₂ : ℕ) := t.strictMono hj
    omega)
  obtain ⟨p, c, s, _, hs_mono, hrange_s, heval_s⟩ :=
    exists_combWord_blockSeqWord d α b hb_mono hord_b m a τ hτ_mono
  let j₀ : Fin m := ⟨0, m.pos⟩
  let K_fin : Finset (Fin r) := Finset.univ.image τ
  have hK_ne : K_fin.Nonempty := ⟨τ j₀, Finset.mem_image_of_mem τ (Finset.mem_univ j₀)⟩
  let K : Semigroup.NonemptyFinset (Fin r) := ⟨K_fin, hK_ne⟩
  let L_fin : Finset ℕ+ := K_fin.biUnion (fun i ↦ (H i : Finset ℕ+))
  have hL_ne : L_fin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (H (τ j₀)).nonempty
    exact ⟨x₀, Finset.mem_biUnion.mpr
      ⟨τ j₀, Finset.mem_image_of_mem τ (Finset.mem_univ j₀), hx₀⟩⟩
  let L : Semigroup.NonemptyFinset ℕ+ := ⟨L_fin, hL_ne⟩
  have hLFU : L ∈ finiteUnionsFin H := mem_finiteUnionsFin_iff.mpr ⟨K, fun _ ↦ Finset.mem_biUnion⟩
  have hmem_L_iff : ∀ x : ℕ+, x ∈ L ↔ x ∈ Set.range s := by
    intro x
    change x ∈ L_fin ↔ x ∈ Set.range s
    rw [hrange_s]
    simp only [L_fin, K_fin, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      have hmem_range : x ∈ Set.range (b (τ j)) := by
        simpa [b, Finset.range_orderEmbOfFin] using hx
      obtain ⟨u, rfl⟩ := hmem_range
      exact ⟨j, u, rfl⟩
    · rintro ⟨j, u, rfl⟩
      exact ⟨τ j, ⟨j, rfl⟩, Finset.orderEmbOfFin_mem (H (τ j) : Finset ℕ+) (hcard (τ j)) u⟩
  have hL_eq_image : Finset.univ.image s = (L : Finset ℕ+) := by
    ext x
    simp [hmem_L_iff]
  have hL_card : (L.card : ℕ) = p := by
    rw [Semigroup.NonemptyFinset.card_coe, ← hL_eq_image,
      Finset.card_image_of_injective _ hs_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hLΘ : L ∈ thetaSet A F := by
    rw [mem_thetaSet_iff]
    have hmL : (L.card : ℕ) = p := hL_card
    have hmL_succ : (L.card : ℕ) + 1 = p + 1 := congrArg (· + 1) hmL
    have hs_eq : s ∘ Fin.cast hmL = L.toIncreasingTuple :=
      Finset.orderEmbOfFin_unique rfl (fun idx ↦ (hmem_L_iff _).mpr ⟨_, rfl⟩)
        (hs_mono.comp (Fin.castOrderIso hmL).strictMono)
    refine ⟨c ∘ Fin.cast hmL_succ, fun f hf ↦ ?_⟩
    rw [← hs_eq, combWord_cast hmL, ← heval_s f,
      ← combWord_eq_blockSeqWord d α b g hg m a t ht_lt f]
    exact hmem (g f) (Finset.mem_image_of_mem g hf)
  exact ⟨L, hLΘ, hLFU⟩

/-- For a combinatorially rich subset $A \subseteq S$ and a nonempty finite family
$F \in \mathcal{P}_f(\mathbb{N}_+ \to S)$ with $|F| \le k$, $\Theta(A, F)$ is an
$\mathrm{IP}_{r(A, k)}^*$-set in $\mathcal{P}_f(\mathbb{N}_+)$. -/
theorem thetaSet_isIPrStar_crRadius {S : Type*} [Semigroup S] {A : Set S}
    (hA : A.IsCRSet) {F : Semigroup.NonemptyFinset (ℕ+ → S)} {k : ℕ+}
    (hk : F.card ≤ k) :
    IsIPrStar (crRadius hA k) (thetaSet A F) :=
  thetaSet_isIPrStar hk (crRadius_spec hA k)

end Papers.arxiv_2402_09053
