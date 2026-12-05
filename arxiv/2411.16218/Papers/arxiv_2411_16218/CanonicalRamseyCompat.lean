module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multipartite Canonical Ramsey Compatibility Helpers

Self-contained definitions and proof of Rado's multipartite canonization theorem
(`Finset.IsCanonicalBox`, `Nat.IsMultipartiteErdosRado`, `Nat.multipartiteErdosRado`, and
`Nat.bipartiteErdosRado`) used by `Papers.arxiv_2411_16218.Defs`, `LowerBound`, and `MainResult`.
-/

@[expose] public section

open scoped Finset

/-- A colouring `ϕ` of `Fin k → β` is `J`-canonical on the `k`-partite box `U` if two tuples in `U`
receive the same colour if and only if they agree on all coordinates in `J`. -/
def Finset.IsCanonicalBox {k : ℕ} {β C : Type*} (J : Finset (Fin k)) (ϕ : (Fin k → β) → C)
    (U : Fin k → Finset β) : Prop :=
  ∀ ⦃a b : Fin k → β⦄, (∀ i, a i ∈ U i) → (∀ i, b i ∈ U i) →
    (ϕ a = ϕ b ↔ ∀ i ∈ J, a i = b i)

/-- Unfolding characterization of `Finset.IsCanonicalBox`. -/
lemma Finset.isCanonicalBox_iff {k : ℕ} {β C : Type*} {J : Finset (Fin k)}
    {ϕ : (Fin k → β) → C} {U : Fin k → Finset β} :
    Finset.IsCanonicalBox J ϕ U ↔
      ∀ ⦃a b : Fin k → β⦄, (∀ i, a i ∈ U i) → (∀ i, b i ∈ U i) →
        (ϕ a = ϕ b ↔ ∀ i ∈ J, a i = b i) := Iff.rfl

/-- Arrow predicate for multipartite canonical Ramsey numbers: every colouring of `Fin k → Fin n`
admits a canonical `t`-box. -/
def Nat.IsMultipartiteErdosRado (k n t : ℕ) : Prop :=
  ∀ ϕ : (Fin k → Fin n) → ℕ, ∃ (U : Fin k → Finset (Fin n)) (J : Finset (Fin k)),
    (∀ i, #(U i) = t) ∧ Finset.IsCanonicalBox J ϕ U

/-- Unfolding characterization of `Nat.IsMultipartiteErdosRado`. -/
lemma Nat.isMultipartiteErdosRado_iff {k n t : ℕ} :
    Nat.IsMultipartiteErdosRado k n t ↔
      ∀ ϕ : (Fin k → Fin n) → ℕ, ∃ (U : Fin k → Finset (Fin n)) (J : Finset (Fin k)),
        (∀ i, #(U i) = t) ∧ Finset.IsCanonicalBox J ϕ U := Iff.rfl

/-- Upward monotonicity of `Nat.IsMultipartiteErdosRado` in the host part size `n`. -/
theorem Nat.IsMultipartiteErdosRado.mono_left {k n n' t : ℕ}
    (h : Nat.IsMultipartiteErdosRado k n t) (hn : n ≤ n') :
    Nat.IsMultipartiteErdosRado k n' t := by
  intro ϕ
  let emb : Fin n ↪ Fin n' := Fin.castLEEmb hn
  obtain ⟨U, J, hU, hcan⟩ := h (fun a ↦ ϕ (fun i ↦ emb (a i)))
  refine ⟨fun i ↦ (U i).map emb, J, fun i ↦ by rw [Finset.card_map, hU i], ?_⟩
  intro a b ha hb
  choose a' ha' hfa using fun i ↦ Finset.mem_map.mp (ha i)
  choose b' hb' hfb using fun i ↦ Finset.mem_map.mp (hb i)
  have h1 : ϕ a = ϕ (fun i ↦ emb (a' i)) := congrArg ϕ (funext fun i ↦ (hfa i).symm)
  have h2 : ϕ b = ϕ (fun i ↦ emb (b' i)) := congrArg ϕ (funext fun i ↦ (hfb i).symm)
  rw [h1, h2, hcan ha' hb']
  refine forall₂_congr fun i _ ↦ ?_
  rw [← hfa i, ← hfb i, emb.injective.eq_iff]

/-- Downward monotonicity of `Nat.IsMultipartiteErdosRado` in the target part size `t`. -/
theorem Nat.IsMultipartiteErdosRado.mono_right {k n t t' : ℕ}
    (h : Nat.IsMultipartiteErdosRado k n t) (ht : t' ≤ t) :
    Nat.IsMultipartiteErdosRado k n t' := by
  intro ϕ
  obtain ⟨U, J, hU, hcan⟩ := h ϕ
  choose V hVsub hVcard using fun i ↦ Finset.exists_subset_card_eq (ht.trans_eq (hU i).symm)
  exact ⟨V, J, hVcard, fun a b ha hb ↦ hcan (fun i ↦ hVsub i (ha i)) (fun i ↦ hVsub i (hb i))⟩

/-- Lower bound `t ≤ n` whenever `1 ≤ k` and `Nat.IsMultipartiteErdosRado k n t` holds. -/
theorem Nat.le_of_isMultipartiteErdosRado {k n t : ℕ} (hk : 1 ≤ k)
    (h : Nat.IsMultipartiteErdosRado k n t) : t ≤ n := by
  obtain ⟨U, _, hU, _⟩ := h (fun _ ↦ 0)
  let i₀ : Fin k := ⟨0, by omega⟩
  have hle : #(U i₀) ≤ #(Finset.univ : Finset (Fin n)) :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa [hU i₀] using hle

namespace Papers.arxiv_2411_16218.CanonicalRamseyCompat

/-- Multicolour 1D ordered pair Ramsey theorem with colour-dependent target sizes. -/
private lemma exists_mono_pair_vec :
    ∀ (s q : ℕ) (r : Fin q → ℕ), (∑ i : Fin q, r i = s) →
      ∃ N : ℕ, ∀ c : Fin N → Fin N → Fin q,
        ∃ (i : Fin q) (A : Finset (Fin N)),
          #A = r i ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → c a b = i := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro q r hs
    rcases q with _ | q
    · exact ⟨1, fun c ↦ (c 0 0).elim0⟩
    · by_cases hzero : ∃ i : Fin (q + 1), r i = 0
      · obtain ⟨i, hi⟩ := hzero
        exact ⟨0, fun _ ↦ ⟨i, ∅, by simp [hi], by simp⟩⟩
      · push Not at hzero
        have hpos : ∀ i : Fin (q + 1), 1 ≤ r i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
        have hstep : ∀ j : Fin (q + 1), ∃ M : ℕ,
            ∀ c : Fin M → Fin M → Fin (q + 1),
              ∃ (i : Fin (q + 1)) (A : Finset (Fin M)),
                #A = Function.update r j (r j - 1) i ∧
                  ∀ a ∈ A, ∀ b ∈ A, a < b → c a b = i := by
          intro j
          have hsum_lt : ∑ i : Fin (q + 1), Function.update r j (r j - 1) i < s := by
            rw [← hs, Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
            have hadd := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
            have hj := hpos j
            omega
          exact ih _ hsum_lt (q + 1) (Function.update r j (r j - 1)) rfl
        choose M hM using hstep
        refine ⟨1 + ∑ j : Fin (q + 1), M j, fun c ↦ ?_⟩
        let N := 1 + ∑ j : Fin (q + 1), M j
        let v₀ : Fin N := ⟨0, by omega⟩
        let U : Finset (Fin N) := Finset.univ.erase v₀
        let fiber : Fin (q + 1) → Finset (Fin N) := fun j ↦ U.filter (fun u ↦ c v₀ u = j)
        have hcardU : #U = ∑ j : Fin (q + 1), M j := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
          omega
        have hsum_fiber : ∑ j : Fin (q + 1), #(fiber j) = ∑ j : Fin (q + 1), M j := by
          rw [← hcardU, ← Finset.card_biUnion]
          · congr 1
            ext u
            simp [fiber]
          · intro j₁ _ j₂ _ hne
            change Disjoint (fiber j₁) (fiber j₂)
            rw [Finset.disjoint_left]
            intro u hu₁ hu₂
            exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
        have hex : ∃ j : Fin (q + 1), M j ≤ #(fiber j) := by
          by_contra hall
          push Not at hall
          have hle_rest :
              ∑ j ∈ Finset.univ.erase (0 : Fin (q + 1)), #(fiber j) ≤
                ∑ j ∈ Finset.univ.erase (0 : Fin (q + 1)), M j :=
            Finset.sum_le_sum fun j _ ↦ le_of_lt (hall j)
          have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ #(fiber j)) (Finset.mem_univ 0)
          have h2 := Finset.add_sum_erase Finset.univ M (Finset.mem_univ 0)
          have h0 := hall 0
          omega
        obtain ⟨j, hjM⟩ := hex
        obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hjM
        let e : Fin (M j) ↪o Fin N := W.orderEmbOfFin hWcard
        obtain ⟨i, A', hA'card, hA'mono⟩ := hM j (fun x y ↦ c (e x) (e y))
        let A : Finset (Fin N) := A'.map e.toEmbedding
        have hAcard : #A = Function.update r j (r j - 1) i := by
          rw [Finset.card_map, hA'card]
        have hAsubW : A ⊆ W := by
          intro u hu
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
          exact W.orderEmbOfFin_mem hWcard x
        have hAmono : ∀ a ∈ A, ∀ b ∈ A, a < b → c a b = i := by
          intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
          exact hA'mono x hx y hy (e.lt_iff_lt.mp hab)
        have hv₀_lt : ∀ u ∈ A, v₀ < u := by
          intro u hu
          have huU : u ∈ U := (Finset.mem_filter.mp (hWsub (hAsubW hu))).1
          have hne : u ≠ v₀ := (Finset.mem_erase.mp huU).1
          exact lt_of_le_of_ne (Fin.zero_le u) hne.symm
        by_cases hij : i = j
        · subst hij
          have hv₀_not : v₀ ∉ A := fun hmem ↦ (lt_irrefl v₀) (hv₀_lt v₀ hmem)
          refine ⟨i, insert v₀ A, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hv₀_not, hAcard, Function.update_self]
            have hi := hpos i
            omega
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | haA
            · rcases Finset.mem_insert.mp hb with rfl | hbA
              · exact (lt_irrefl _ hab).elim
              · exact (Finset.mem_filter.mp (hWsub (hAsubW hbA))).2
            · rcases Finset.mem_insert.mp hb with rfl | hbA
              · exact (lt_asymm (hv₀_lt a haA) hab).elim
              · exact hAmono a haA b hbA hab
        · refine ⟨i, A, ?_, hAmono⟩
          simpa [Function.update_of_ne hij] using hAcard

/-- Multicolour 1D ordered pair Ramsey theorem with uniform target size. -/
private lemma exists_mono_pair (q m : ℕ) :
    ∃ N : ℕ, ∀ c : Fin N → Fin N → Fin q,
      ∃ (col : Fin q) (S : Finset (Fin N)),
        #S = m ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → c a b = col := by
  obtain ⟨N, hN⟩ := exists_mono_pair_vec (∑ _ : Fin q, m) q (fun _ ↦ m) rfl
  exact ⟨N, hN⟩

/-- Finite-colour `k`-partite box Ramsey theorem. -/
private lemma exists_mono_box (k q t : ℕ) (hq : 1 ≤ q) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin k → Fin N) → Fin q,
      ∃ (U : Fin k → Finset (Fin N)) (col : Fin q),
        (∀ i, #(U i) = t) ∧ ∀ a : Fin k → Fin N, (∀ i, a i ∈ U i) → c a = col := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun c ↦ ?_⟩
    refine ⟨fun i ↦ i.elim0, c Fin.elim0, fun i ↦ i.elim0, fun a _ ↦ ?_⟩
    exact congrArg c (Subsingleton.elim a Fin.elim0)
  | succ k ih =>
    obtain ⟨M, hMpos, hM⟩ := ih
    let F := (Fin k → Fin M) → Fin q
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have : Nonempty F := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let Q := Fintype.card F
    let N := max M (Q * t + 1)
    have hMN : M ≤ N := le_max_left _ _
    have hNpos : 1 ≤ N := le_trans hMpos hMN
    refine ⟨N, hNpos, fun c ↦ ?_⟩
    let emb : Fin M ↪ Fin N := Fin.castLEEmb hMN
    let g : Fin N → F := fun x y ↦ c (Fin.cons x (fun i ↦ emb (y i)))
    have hpig : Fintype.card F * t ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      exact le_trans (Nat.le_succ _) (le_max_right _ _)
    obtain ⟨h, hfib⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := g) hpig
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hfib
    obtain ⟨U', col, hU'card, hU'mono⟩ := hM h
    let U : Fin (k + 1) → Finset (Fin N) := Fin.cons X (fun i ↦ (U' i).map emb)
    refine ⟨U, col, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [U] using hXcard
      · intro j
        simpa [U] using hU'card j
    · intro a ha
      have ha0 : g (a 0) = h := (Finset.mem_filter.mp (hXsub (ha 0))).2
      have hsucc : ∀ j : Fin k, ∃ y ∈ U' j, emb y = a j.succ := fun j ↦
        Finset.mem_map.mp (by simpa [U] using ha j.succ)
      choose y hy hyeq using hsucc
      have haeq : a = Fin.cons (a 0) (fun j ↦ emb (y j)) := by
        funext i
        refine Fin.cases rfl (fun j ↦ (hyeq j).symm) i
      rw [haeq]
      change g (a 0) y = col
      rw [ha0]
      exact hU'mono y hy

/-- Iterated `k`-dimensional canonization across a finite family of `r` colourings. -/
private lemma exists_iterated_canonicalBox {k : ℕ}
    (ih : ∀ s : ℕ, ∃ n : ℕ, 1 ≤ n ∧ Nat.IsMultipartiteErdosRado k n s)
    (m : ℕ) : ∀ r : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      ∀ f : Fin r → (Fin k → Fin M) → ℕ,
        ∃ (B : Fin k → Finset (Fin M)) (J : Fin r → Finset (Fin k)),
          (∀ i, #(B i) = m) ∧ ∀ x : Fin r, Finset.IsCanonicalBox (J x) (f x) B := by
  intro r
  induction r with
  | zero =>
    refine ⟨max m 1, le_max_right _ _, fun _ ↦ ?_⟩
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (max m 1)))) (n := m) (by simp)
    exact ⟨fun _ ↦ S, Fin.elim0, fun _ ↦ hScard, fun x ↦ x.elim0⟩
  | succ r ihr =>
    obtain ⟨M₁, _, hM₁⟩ := ihr
    obtain ⟨M₂, hM₂pos, hM₂⟩ := ih M₁
    refine ⟨M₂, hM₂pos, fun f ↦ ?_⟩
    obtain ⟨U₀, J₀, hU₀card, hU₀can⟩ := hM₂ (f 0)
    let e : ∀ i : Fin k, Fin M₁ ↪ Fin M₂ := fun i ↦ ((U₀ i).orderEmbOfFin (hU₀card i)).toEmbedding
    let f' : Fin r → (Fin k → Fin M₁) → ℕ := fun x y ↦ f x.succ (fun i ↦ e i (y i))
    obtain ⟨B', J', hB'card, hB'can⟩ := hM₁ f'
    let B : Fin k → Finset (Fin M₂) := fun i ↦ (B' i).map (e i)
    refine ⟨B, Fin.cons J₀ J', fun i ↦ by rw [Finset.card_map, hB'card i], ?_⟩
    intro x
    refine Fin.cases ?_ ?_ x
    · intro a b ha hb
      have haU : ∀ i, a i ∈ U₀ i := by
        intro i
        obtain ⟨u, _, hiu⟩ := Finset.mem_map.mp (ha i)
        rw [← hiu]
        exact (U₀ i).orderEmbOfFin_mem (hU₀card i) u
      have hbU : ∀ i, b i ∈ U₀ i := by
        intro i
        obtain ⟨u, _, hiu⟩ := Finset.mem_map.mp (hb i)
        rw [← hiu]
        exact (U₀ i).orderEmbOfFin_mem (hU₀card i) u
      exact hU₀can haU hbU
    · intro x' a b ha hb
      choose a' ha' hfa using fun i ↦ Finset.mem_map.mp (ha i)
      choose b' hb' hfb using fun i ↦ Finset.mem_map.mp (hb i)
      have h1 : f x'.succ a = f' x' a' := congrArg (f x'.succ) (funext fun i ↦ (hfa i).symm)
      have h2 : f x'.succ b = f' x' b' := congrArg (f x'.succ) (funext fun i ↦ (hfb i).symm)
      simp only [Fin.cons_succ]
      rw [h1, h2, hB'can x' ha' hb']
      refine forall₂_congr fun i _ ↦ ?_
      rw [← hfa i, ← hfb i, (e i).injective.eq_iff]

end Papers.arxiv_2411_16218.CanonicalRamseyCompat

open Papers.arxiv_2411_16218.CanonicalRamseyCompat in
/-- Rado's multipartite canonization theorem: for every `k` and `t`, there exists `n ≥ 1` such that
every colouring of `Fin k → Fin n` contains a canonical `t`-box. -/
theorem Nat.exists_isMultipartiteErdosRado (k t : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.IsMultipartiteErdosRado k n t := by
  induction k generalizing t with
  | zero =>
    refine ⟨1, le_rfl, fun ϕ ↦ ?_⟩
    refine ⟨fun i ↦ i.elim0, ∅, fun i ↦ i.elim0, ?_⟩
    intro a b _ _
    simp [Subsingleton.elim a b]
  | succ k ih =>
    let m : ℕ := max t 3
    obtain ⟨M_box, _, hM_box⟩ := exists_mono_box k 2 t (by omega)
    let Pat := (Fin k → Fin M_box) × (Fin k → Fin M_box) → Bool
    let Q_pat := Fintype.card Pat
    obtain ⟨N₁, hN₁⟩ := exists_mono_pair Q_pat m
    let N₀ : ℕ := Fintype.card (Finset (Fin k)) * N₁ + 1
    obtain ⟨M_init, _, hM_init⟩ := exists_iterated_canonicalBox ih M_box N₀
    let N : ℕ := max N₀ M_init
    have hN₀_le : N₀ ≤ N := le_max_left _ _
    have hM_le : M_init ≤ N := le_max_right _ _
    refine ⟨N, le_trans (Nat.le_add_left 1 _) hN₀_le, fun ϕ ↦ ?_⟩
    let embX : Fin N₀ ↪ Fin N := Fin.castLEEmb hN₀_le
    let embY : Fin M_init ↪ Fin N := Fin.castLEEmb hM_le
    let f : Fin N₀ → (Fin k → Fin M_init) → ℕ :=
      fun x y ↦ ϕ (Fin.cons (embX x) (fun i ↦ embY (y i)))
    obtain ⟨B, J_fun, hBcard, hBcan⟩ := hM_init f
    have hpigJ : Fintype.card (Finset (Fin k)) * N₁ ≤ Fintype.card (Fin N₀) := by
      rw [Fintype.card_fin]
      exact Nat.le_succ _
    obtain ⟨J, hJfib⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := J_fun) hpigJ
    obtain ⟨X₁, hX₁sub, hX₁card⟩ := Finset.exists_subset_card_eq hJfib
    let eX : Fin N₁ ↪o Fin N₀ := X₁.orderEmbOfFin hX₁card
    let eB : ∀ i : Fin k, Fin M_box ↪ Fin M_init :=
      fun i ↦ ((B i).orderEmbOfFin (hBcard i)).toEmbedding
    let ψ : Fin N₁ → (Fin k → Fin M_box) → ℕ := fun x y ↦ f (eX x) (fun i ↦ eB i (y i))
    have hψcan : ∀ (x : Fin N₁) (y z : Fin k → Fin M_box),
        ψ x y = ψ x z ↔ ∀ i ∈ J, y i = z i := by
      intro x y z
      have hxJ : J_fun (eX x) = J :=
        (Finset.mem_filter.mp (hX₁sub (X₁.orderEmbOfFin_mem hX₁card x))).2
      have hyB : ∀ i, eB i (y i) ∈ B i := fun i ↦ (B i).orderEmbOfFin_mem (hBcard i) (y i)
      have hzB : ∀ i, eB i (z i) ∈ B i := fun i ↦ (B i).orderEmbOfFin_mem (hBcard i) (z i)
      have hcan := hBcan (eX x) hyB hzB
      rw [hxJ] at hcan
      rw [show ψ x y = f (eX x) (fun i ↦ eB i (y i)) from rfl,
        show ψ x z = f (eX x) (fun i ↦ eB i (z i)) from rfl, hcan]
      exact forall₂_congr fun i _ ↦ (eB i).injective.eq_iff
    let eqPat : Pat ≃ Fin Q_pat := Fintype.equivFin Pat
    let patCol : Fin N₁ → Fin N₁ → Fin Q_pat :=
      fun x₁ x₂ ↦ eqPat (fun p ↦ decide (ψ x₁ p.1 = ψ x₂ p.2))
    obtain ⟨col, S, hScard, hSmono⟩ := hN₁ patCol
    let P : Pat := eqPat.symm col
    have hP : ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → ∀ y z : Fin k → Fin M_box,
        ψ x₁ y = ψ x₂ z ↔ P (y, z) = true := by
      intro x₁ hx₁ x₂ hx₂ hlt y z
      have hEq := eqPat.injective
        ((hSmono x₁ hx₁ x₂ hx₂ hlt).trans (eqPat.apply_symm_apply col).symm)
      have hval := congrFun hEq (y, z)
      simpa using (decide_eq_true_iff.symm.trans (by rw [hval]))
    have hP_diag : ∀ y z : Fin k → Fin M_box, P (y, z) = true → P (y, y) = true := by
      intro y z hPyz
      let eS : Fin m ↪o Fin N₁ := S.orderEmbOfFin hScard
      have h3m : 3 ≤ m := le_max_right t 3
      let x₁ : Fin N₁ := eS ⟨0, by omega⟩
      let x₂ : Fin N₁ := eS ⟨1, by omega⟩
      let x₃ : Fin N₁ := eS ⟨2, by omega⟩
      have hx₁ : x₁ ∈ S := S.orderEmbOfFin_mem hScard ⟨0, by omega⟩
      have hx₂ : x₂ ∈ S := S.orderEmbOfFin_mem hScard ⟨1, by omega⟩
      have hx₃ : x₃ ∈ S := S.orderEmbOfFin_mem hScard ⟨2, by omega⟩
      have h12lt : x₁ < x₂ := eS.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
      have h23lt : x₂ < x₃ := eS.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
      have h13lt : x₁ < x₃ := lt_trans h12lt h23lt
      have h12 : ψ x₁ y = ψ x₂ z := (hP x₁ hx₁ x₂ hx₂ h12lt y z).mpr hPyz
      have h23 : ψ x₂ y = ψ x₃ z := (hP x₂ hx₂ x₃ hx₃ h23lt y z).mpr hPyz
      have h13 : ψ x₁ y = ψ x₃ z := (hP x₁ hx₁ x₃ hx₃ h13lt y z).mpr hPyz
      have h2y2z : ψ x₂ y = ψ x₂ z := h23.trans (h13.symm.trans h12)
      exact (hP x₁ hx₁ x₂ hx₂ h12lt y y).mp (h12.trans h2y2z.symm)
    let diagCol : (Fin k → Fin M_box) → Fin 2 := fun y ↦ if P (y, y) then 1 else 0
    obtain ⟨B', dcol, hB'card, hB'mono⟩ := hM_box diagCol
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq
      (s := S) (n := t) (by rw [hScard]; exact le_max_left t 3)
    let embS : Fin N₁ ↪ Fin N := eX.toEmbedding.trans embX
    let embB : ∀ i : Fin k, Fin M_box ↪ Fin N := fun i ↦ (eB i).trans embY
    let U : Fin (k + 1) → Finset (Fin N) := Fin.cons (S'.map embS) (fun i ↦ (B' i).map (embB i))
    have hUcard : ∀ i : Fin (k + 1), #(U i) = t := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [U, hS'card]
      · intro j
        simp [U, hB'card j]
    have hdecomp : ∀ a : Fin (k + 1) → Fin N, (∀ i, a i ∈ U i) →
        ∃ (x : Fin N₁) (y : Fin k → Fin M_box),
          x ∈ S' ∧ (∀ i, y i ∈ B' i) ∧ a 0 = embS x ∧ (∀ i, a i.succ = embB i (y i)) ∧
            ϕ a = ψ x y := by
      intro a ha
      obtain ⟨x, hxS', hx0⟩ := Finset.mem_map.mp (by simpa [U] using ha 0)
      choose y hyB' hyi using fun i : Fin k ↦ Finset.mem_map.mp (by simpa [U] using ha i.succ)
      refine ⟨x, y, hxS', hyB', hx0.symm, fun i ↦ (hyi i).symm, ?_⟩
      have haeq : a = Fin.cons (embX (eX x)) (fun i ↦ embY (eB i (y i))) := by
        funext i
        refine Fin.cases hx0.symm (fun j ↦ (hyi j).symm) i
      rw [haeq]
    by_cases hd : dcol = 1
    · refine ⟨U, J.map (Fin.succEmb k), hUcard, ?_⟩
      intro a b ha hb
      obtain ⟨xa, ya, hxa, hya, ha0, hasucc, hϕa⟩ := hdecomp a ha
      obtain ⟨xb, yb, hxb, hyb, hb0, hbsucc, hϕb⟩ := hdecomp b hb
      have hdiag : ∀ y : Fin k → Fin M_box, (∀ i, y i ∈ B' i) → P (y, y) = true := by
        intro y hy
        have h1 : diagCol y = 1 := (hB'mono y hy).trans hd
        dsimp only [diagCol] at h1
        cases hPy : P (y, y)
        · simp [hPy] at h1
        · rfl
      have hshift : ψ xa ya = ψ xb ya := by
        rcases lt_trichotomy xa xb with hlt | rfl | hgt
        · exact (hP xa (hS'sub hxa) xb (hS'sub hxb) hlt ya ya).mpr (hdiag ya hya)
        · rfl
        · exact ((hP xb (hS'sub hxb) xa (hS'sub hxa) hgt ya ya).mpr (hdiag ya hya)).symm
      rw [hϕa, hϕb, hshift, hψcan xb ya yb]
      constructor
      · intro hagree j hj
        obtain ⟨i, hiJ, rfl⟩ := Finset.mem_map.mp hj
        change a i.succ = b i.succ
        rw [hasucc i, hbsucc i, hagree i hiJ]
      · intro hagree i hiJ
        have hEq := hagree i.succ (Finset.mem_map.mpr ⟨i, hiJ, rfl⟩)
        rw [hasucc i, hbsucc i] at hEq
        exact (embB i).injective hEq
    · have hd0 : dcol = 0 := by omega
      refine ⟨U, insert 0 (J.map (Fin.succEmb k)), hUcard, ?_⟩
      intro a b ha hb
      obtain ⟨xa, ya, hxa, hya, ha0, hasucc, hϕa⟩ := hdecomp a ha
      obtain ⟨xb, yb, hxb, hyb, hb0, hbsucc, hϕb⟩ := hdecomp b hb
      have hdiag : ∀ y : Fin k → Fin M_box, (∀ i, y i ∈ B' i) → P (y, y) = false := by
        intro y hy
        have h0 : diagCol y = 0 := (hB'mono y hy).trans hd0
        dsimp only [diagCol] at h0
        cases hPy : P (y, y)
        · rfl
        · simp [hPy] at h0
      rw [hϕa, hϕb]
      constructor
      · intro hψeq
        have hxab : xa = xb := by
          rcases lt_trichotomy xa xb with hlt | heq | hgt
          · have hPyz := (hP xa (hS'sub hxa) xb (hS'sub hxb) hlt ya yb).mp hψeq
            have hT := hP_diag ya yb hPyz
            rw [hdiag ya hya] at hT
            cases hT
          · exact heq
          · have hPzy := (hP xb (hS'sub hxb) xa (hS'sub hxa) hgt yb ya).mp hψeq.symm
            have hT := hP_diag yb ya hPzy
            rw [hdiag yb hyb] at hT
            cases hT
        subst hxab
        have hagree := (hψcan xa ya yb).mp hψeq
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · rw [ha0, hb0]
        · obtain ⟨i, hiJ, rfl⟩ := Finset.mem_map.mp hj'
          change a i.succ = b i.succ
          rw [hasucc i, hbsucc i, hagree i hiJ]
      · intro hagree
        have h0eq : a 0 = b 0 := hagree 0 (Finset.mem_insert_self 0 _)
        rw [ha0, hb0] at h0eq
        have hxab : xa = xb := embS.injective h0eq
        subst hxab
        refine (hψcan xa ya yb).mpr fun i hiJ ↦ ?_
        have hEq := hagree i.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiJ, rfl⟩))
        rw [hasucc i, hbsucc i] at hEq
        exact (embB i).injective hEq

/-- The multipartite Erdős–Rado canonical Ramsey number `ER_k(t)`. -/
noncomputable def Nat.multipartiteErdosRado (k t : ℕ) : ℕ :=
  sInf {n : ℕ | Nat.IsMultipartiteErdosRado k n t}

/-- `Nat.multipartiteErdosRado k t` is the least natural number satisfying
`Nat.IsMultipartiteErdosRado k n t`. -/
theorem Nat.isLeast_multipartiteErdosRado {k t : ℕ} (_hk : 1 ≤ k) (_ht : 1 ≤ t) :
    IsLeast {n : ℕ | Nat.IsMultipartiteErdosRado k n t} (Nat.multipartiteErdosRado k t) := by
  obtain ⟨n, _, hn⟩ := Nat.exists_isMultipartiteErdosRado k t
  exact ⟨Nat.sInf_mem ⟨n, hn⟩, fun _ hm ↦ Nat.sInf_le hm⟩

/-- The bipartite Erdős–Rado canonical Ramsey number `ER_2(t)`. -/
noncomputable def Nat.bipartiteErdosRado (t : ℕ) : ℕ :=
  Nat.multipartiteErdosRado 2 t

/-- Characterization of `Nat.bipartiteErdosRado t` as `Nat.multipartiteErdosRado 2 t`. -/
theorem Nat.bipartiteErdosRado_eq_multipartiteErdosRado_two {t : ℕ} (_ht : 1 ≤ t) :
    Nat.bipartiteErdosRado t = Nat.multipartiteErdosRado 2 t := rfl
