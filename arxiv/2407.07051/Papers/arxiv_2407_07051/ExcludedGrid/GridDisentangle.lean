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

public import Papers.arxiv_2407_07051.ExcludedGrid.GridSplit

/-!
# Excluded Grid Theorem Helper: `GridDisentangle`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridDisentangle

variable {V : Type*}

/-! ### Bounded-degree graph `G*` and BFS path extraction -/

section BoundedDegreePath

/-- In a finite graph `G` of max degree `≤ Δ` (`2 ≤ Δ`), every connected component of size `> Δ ^ ℓ`
contains a simple path of length `ℓ` starting at `r₀`. -/
private lemma exists_path_length_of_deg_le {β : Type*} [Fintype β]
    {G : SimpleGraph β} [DecidableRel G.Adj] {r₀ : β} {Δ ℓ : ℕ}
    (hΔ : 2 ≤ Δ) (hℓ : 1 ≤ ℓ)
    (hdeg : ∀ v : β, #(G.neighborFinset v) ≤ Δ)
    (S : Finset β) (hS_reach : ∀ v ∈ S, G.Reachable r₀ v)
    (hcard : Δ ^ ℓ < #S) :
    ∃ (z : β) (p : G.Walk r₀ z), p.IsPath ∧ p.length = ℓ := by
  classical
  let ball : ℕ → Finset β := fun d ↦
    Finset.univ.filter fun v : β ↦ ∃ w : G.Walk r₀ v, w.length ≤ d
  have hball0 : #(ball 0) ≤ 1 := by
    have h0 : ball 0 ⊆ {r₀} := by
      intro v hv
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hv).2
      cases w with
      | nil => exact Finset.mem_singleton_self r₀
      | cons _ _ => simp at hw
    exact (Finset.card_le_card h0).trans (by simp)
  have hball_step : ∀ k : ℕ, #(ball (k + 1)) ≤ 1 + Δ * #(ball k) := by
    intro k
    have hsub : ball (k + 1) ⊆ {r₀} ∪ (ball k).biUnion (fun u ↦ G.neighborFinset u) := by
      intro v hv
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hv).2
      cases hrw : w.reverse with
      | nil => exact Finset.mem_union_left _ (Finset.mem_singleton_self r₀)
      | @cons _ u _ hadj q_rev =>
          have hq_len : q_rev.reverse.length ≤ k := by
            have := congrArg Walk.length hrw
            simp only [Walk.length_reverse, Walk.length_cons] at this
            rw [Walk.length_reverse]; omega
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q_rev.reverse, hq_len⟩
          · exact (mem_neighborFinset G u _).mpr hadj.symm
    calc #(ball (k + 1))
        ≤ #({r₀} ∪ (ball k).biUnion fun u ↦ G.neighborFinset u) := Finset.card_le_card hsub
      _ ≤ #({r₀} : Finset β) + #((ball k).biUnion fun u ↦ G.neighborFinset u) :=
          Finset.card_union_le _ _
      _ = 1 + #((ball k).biUnion fun u ↦ G.neighborFinset u) := by simp
      _ ≤ 1 + ∑ u ∈ ball k, #(G.neighborFinset u) :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _u ∈ ball k, Δ :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u _ ↦ hdeg u) 1
      _ = 1 + Δ * #(ball k) := by simp [mul_comm]
  have hgeom : ∀ k : ℕ, #(ball k) * (Δ - 1) + 1 ≤ Δ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
        have : #(ball 0) * (Δ - 1) + 1 ≤ 1 * (Δ - 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hball0) 1
        simp only [zero_add, pow_one]
        omega
    | succ k ihk =>
        have hmul := Nat.mul_le_mul_right (Δ - 1) (hball_step k)
        have hmul_ih := Nat.mul_le_mul_left Δ ihk
        have hring : (1 + Δ * #(ball k)) * (Δ - 1) + 1 =
            Δ * (#(ball k) * (Δ - 1) + 1) := by
          have hΔ1 : (Δ - 1) + 1 = Δ := by omega
          calc (1 + Δ * #(ball k)) * (Δ - 1) + 1
              = Δ * (#(ball k) * (Δ - 1)) + ((Δ - 1) + 1) := by ring
            _ = Δ * (#(ball k) * (Δ - 1)) + Δ := by rw [hΔ1]
            _ = Δ * (#(ball k) * (Δ - 1) + 1) := by ring
        calc #(ball (k + 1)) * (Δ - 1) + 1
            ≤ (1 + Δ * #(ball k)) * (Δ - 1) + 1 := Nat.add_le_add_right hmul 1
          _ = Δ * (#(ball k) * (Δ - 1) + 1) := hring
          _ ≤ Δ * Δ ^ (k + 1) := hmul_ih
          _ = Δ ^ (k + 2) := by ring
  have hball_pow : ∀ d : ℕ, #(ball d) ≤ Δ ^ (d + 1) := by
    intro d
    have hg := hgeom d
    have hpos : 1 ≤ Δ - 1 := by omega
    have hle1 : #(ball d) ≤ #(ball d) * (Δ - 1) := Nat.le_mul_of_pos_right _ hpos
    omega
  have hlt : #(ball (ℓ - 1)) < #S := by
    have hpow := hball_pow (ℓ - 1)
    have hsub1 : ℓ - 1 + 1 = ℓ := by omega
    rw [hsub1] at hpow
    omega
  obtain ⟨z₀, hz₀_S, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hreach : G.Reachable r₀ z₀ := hS_reach z₀ hz₀_S
  have hex_len : ∃ n : ℕ, ∃ w : G.Walk r₀ z₀, w.length = n := by
    obtain ⟨w⟩ := hreach; exact ⟨w.length, w, rfl⟩
  let dmin := Nat.find hex_len
  obtain ⟨wmin, hwmin_len⟩ := Nat.find_spec hex_len
  have hmin_ge : ℓ ≤ dmin := by
    by_contra hlt'
    apply hz₀_not
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, wmin, by omega⟩
  have hpath_ge : ℓ ≤ wmin.toPath.1.length := by
    have hle := Nat.find_min' hex_len ⟨wmin.toPath.1, rfl⟩
    omega
  have hprefix_sub : ∀ {u v : β} (p : G.Walk u v), p.IsPath → ∀ k ≤ p.length,
      ∃ (z : β) (q : G.Walk u z), q.IsPath ∧ q.length = k ∧
        ∀ x ∈ q.support, x ∈ p.support := by
    intro u v p hp k hk
    induction p generalizing k with
    | nil =>
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact ⟨_, Walk.nil, Walk.IsPath.nil, rfl, fun _ h ↦ h⟩
    | @cons a b c hadj p' ih =>
        cases k with
        | zero =>
            exact ⟨a, Walk.nil, Walk.IsPath.nil, rfl,
              fun x hx ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hx
                subst hx; exact List.mem_cons_self ..⟩
        | succ k' =>
            have hk' : k' ≤ p'.length := by simp at hk; omega
            obtain ⟨z, q, hq, hqlen, hqsub⟩ := ih hp.of_cons k' hk'
            have hnot_a : a ∉ q.support := fun ha ↦ by
              have hnd := hp.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (hqsub a ha)
            exact ⟨z, Walk.cons hadj q, Walk.IsPath.cons hq hnot_a, by simp [hqlen],
              fun x hx ↦ by
                rw [Walk.support_cons] at hx ⊢
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hqsub x hx')⟩
  obtain ⟨z, q, hq, hqlen, -⟩ := hprefix_sub wmin.toPath.1 wmin.toPath.2 ℓ hpath_ge
  exact ⟨z, q, hq, hqlen⟩

/-- In any simple path `p`, every vertex `v` is incident to at most `2` edges in `p.edges`. -/
private lemma card_neighbors_of_path_edges_le {β : Type*} [Fintype β] [DecidableEq β]
    {G : SimpleGraph β} {a b : β} (p : G.Walk a b) (hp : p.IsPath) (v : β) :
    #(Finset.univ.filter fun u : β ↦ s(v, u) ∈ p.edges) ≤ 2 := by
  induction p with
  | nil => simp
  | @cons x y z hadj p' ih =>
      have hp' : p'.IsPath := hp.of_cons
      have hxnot : x ∉ p'.support := by
        have hnd := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      by_cases hvx : v = x
      · subst hvx
        have hsub : (Finset.univ.filter fun u : β ↦
            s(v, u) ∈ (Walk.cons hadj p').edges) ⊆ {y} := by
          intro u hu
          have hmem := (Finset.mem_filter.mp hu).2
          rw [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmem'
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨-, rfl⟩ | ⟨hvy, -⟩
            · exact Finset.mem_singleton_self _
            · exact (hadj.ne hvy).elim
          · exfalso
            exact hxnot (Walk.fst_mem_support_of_mem_edges p' hmem')
        exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases hvy : v = y
        · subst hvy
          have hsub : (Finset.univ.filter fun u : β ↦
              s(v, u) ∈ (Walk.cons hadj p').edges) ⊆
              insert x (Finset.univ.filter fun u : β ↦ s(v, u) ∈ p'.edges) := by
            intro u hu
            have hmem := (Finset.mem_filter.mp hu).2
            rw [Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hvx', -⟩ | ⟨-, rfl⟩
              · exact (hvx hvx').elim
              · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem'⟩)
          have hstart : #(Finset.univ.filter fun u : β ↦ s(v, u) ∈ p'.edges) ≤ 1 := by
            cases p' with
            | nil => simp
            | @cons _ w _ hadj' p'' =>
                have hvnot : v ∉ p''.support := by
                  have hnd := hp'.support_nodup
                  rw [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1
                have hsub' : (Finset.univ.filter fun u : β ↦
                    s(v, u) ∈ (Walk.cons hadj' p'').edges) ⊆ {w} := by
                  intro u hu
                  have hmem := (Finset.mem_filter.mp hu).2
                  rw [Walk.edges_cons, List.mem_cons] at hmem
                  rcases hmem with heq | hmem'
                  · rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨-, rfl⟩ | ⟨hvw, -⟩
                    · exact Finset.mem_singleton_self _
                    · exact (hadj'.ne hvw).elim
                  · exact (hvnot (Walk.fst_mem_support_of_mem_edges p'' hmem')).elim
                exact (Finset.card_le_card hsub').trans (by simp)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        · have heq : (Finset.univ.filter fun u : β ↦
              s(v, u) ∈ (Walk.cons hadj p').edges) =
              Finset.univ.filter fun u : β ↦ s(v, u) ∈ p'.edges := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk.edges_cons, List.mem_cons]
            constructor
            · rintro (heq | hmem')
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact (hvx h1).elim
                · exact (hvy h2).elim
              · exact hmem'
            · exact Or.inr
          rw [heq]
          exact ih hp'

end BoundedDegreePath

/-! ### Chebyshev finite-sum random coloring -/

section ChebyshevColoring

private lemma card_fun_agree_on {γ : Type*} [Fintype γ] [DecidableEq γ]
    {ℓ : ℕ} (I : Finset γ) (r : Fin ℓ) :
    #(Finset.univ.filter fun c : γ → Fin ℓ ↦ ∀ y ∈ I, c y = r) =
      ℓ ^ (Fintype.card γ - #I) := by
  classical
  let A : Finset (γ → Fin ℓ) := Finset.univ.filter fun c : γ → Fin ℓ ↦ ∀ y ∈ I, c y = r
  let f : {c : γ → Fin ℓ // c ∈ A} → ({y : γ // y ∉ I} → Fin ℓ) :=
    fun c y ↦ c.1 y.1
  let g : ({y : γ // y ∉ I} → Fin ℓ) → {c : γ → Fin ℓ // c ∈ A} :=
    fun d ↦ ⟨fun y ↦ if hy : y ∈ I then r else d ⟨y, hy⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ by simp [hy]⟩⟩
  have hfg : Function.LeftInverse g f := by
    intro ⟨c, hc⟩
    apply Subtype.ext
    funext y
    dsimp only [f, g]
    by_cases hy : y ∈ I
    · simp [hy, (Finset.mem_filter.mp hc).2 y hy]
    · simp [hy]
  have hgf : Function.RightInverse g f := by
    intro d
    funext ⟨y, hy⟩
    dsimp only [f, g]
    simp [hy]
  have heqv : {c : γ → Fin ℓ // c ∈ A} ≃ ({y : γ // y ∉ I} → Fin ℓ) :=
    ⟨f, g, hfg, hgf⟩
  have hcard1 : #A = Fintype.card {c : γ → Fin ℓ // c ∈ A} := (Fintype.card_coe A).symm
  rw [hcard1, Fintype.card_congr heqv, Fintype.card_fun, Fintype.card_fin]
  have hcompl : Fintype.card {y : γ // y ∉ I} = Fintype.card γ - #I := by
    have h1 : Fintype.card {y : γ // y ∉ I} = #(Finset.univ \ I) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun ⟨y, hy⟩ ↦ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, (Finset.mem_sdiff.mp hy).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  rw [hcompl]

/-- **Single-Flow Chebyshev Bad-Coloring Bound**: for a single nonnegative flow `F` of hop-length
`≤ m` whose internal clusters lie in `U` and each carry load `≤ θ * flowValue F`, at most
`4 * θ * m * ℓ ^ (2 * (m - 1)) * ℓ ^ #U` colorings `c : U → Fin ℓ` drop the `r`-colored surviving
flow below `flowValue F / (2 * ℓ ^ (m - 1))`. -/
private lemma card_bad_colorings_le {U : Finset (Finset V)} [DecidableEq V]
    {ℓ m : ℕ} {θ : ℝ} {F : ClusterFlow (Finset V)} {r : Fin ℓ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hθ : 0 ≤ θ) (hnn : IsNonnegFlow F) (hpos : 0 < flowValue F)
    (hint_len : ∀ pw ∈ F, #(Finset.univ.filter fun y : U ↦ y.1 ∈ pw.1) ≤ m - 1)
    (hlight : ∀ y : U, walkLoad F y.1 ≤ θ * flowValue F) :
    (#(Finset.univ.filter fun c : U → Fin ℓ ↦
        flowValue (F.filter fun pw ↦ decide (∀ y : U, y.1 ∈ pw.1 → c y = r)) <
          flowValue F / (2 * (ℓ : ℝ) ^ (m - 1))) : ℝ) ≤
      (4 * θ * (m : ℝ) * (ℓ : ℝ) ^ (2 * (m - 1))) * ((ℓ : ℝ) ^ #U) := by
  classical
  let n : ℕ := F.length
  let w : Fin n → ℝ := fun i ↦ (F[i]).2
  let I : Fin n → Finset U := fun i ↦ Finset.univ.filter fun y : U ↦ y.1 ∈ (F[i]).1
  let X : (U → Fin ℓ) → ℝ := fun c ↦
    flowValue (F.filter fun pw ↦ decide (∀ y : U, y.1 ∈ pw.1 → c y = r))
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ hnn (F[i]) (List.getElem_mem i.2)
  have hI_le : ∀ i : Fin n, #(I i) ≤ m - 1 := fun i ↦ hint_len (F[i]) (List.getElem_mem i.2)
  have hval_eq : flowValue F = ∑ i : Fin n, w i := flowValue_eq_sum_fin F
  have hX_eq : ∀ c : U → Fin ℓ,
      X c = ∑ i : Fin n, if (∀ y ∈ I i, c y = r) then w i else 0 := by
    intro c
    dsimp only [X]
    rw [flowValue_filter_eq_sum_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (∀ y : U, y.1 ∈ (F[i]).1 → c y = r) ↔ (∀ y ∈ I i, c y = r) := by
      simp [I]
    dsimp only [w]
    simp only [decide_eq_true_eq, hiff]
  let N : ℝ := (ℓ : ℝ) ^ #U
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hNpos : 0 < N := pow_pos hℓpos _
  have hcardU : Fintype.card U = #U := Fintype.card_coe U
  have hagree : ∀ (A : Finset U),
      (∑ c : U → Fin ℓ, if (∀ y ∈ A, c y = r) then (1 : ℝ) else 0) =
        (ℓ : ℝ) ^ (#U - #A) := by
    intro A
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := card_fun_agree_on A r
    rw [hcardU] at hc
    exact_mod_cast hc
  -- Mean `μ := (∑ c, X c) / N`.
  have hsumX : ∑ c : U → Fin ℓ, X c = ∑ i : Fin n, w i * (ℓ : ℝ) ^ (#U - #(I i)) := by
    calc ∑ c : U → Fin ℓ, X c
        = ∑ c : U → Fin ℓ, ∑ i : Fin n, if (∀ y ∈ I i, c y = r) then w i else 0 :=
          Finset.sum_congr rfl fun c _ ↦ hX_eq c
      _ = ∑ i : Fin n, ∑ c : U → Fin ℓ, if (∀ y ∈ I i, c y = r) then w i else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, w i * (ℓ : ℝ) ^ (#U - #(I i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpull : (∑ c : U → Fin ℓ, if (∀ y ∈ I i, c y = r) then w i else 0) =
              w i * ∑ c : U → Fin ℓ, if (∀ y ∈ I i, c y = r) then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
          rw [hpull, hagree (I i)]
  let μ : ℝ := (∑ c : U → Fin ℓ, X c) / N
  have hμ_ge : flowValue F / (ℓ : ℝ) ^ (m - 1) ≤ μ := by
    have hpow_le : ∀ i : Fin n, N ≤ (ℓ : ℝ) ^ (m - 1) * (ℓ : ℝ) ^ (#U - #(I i)) := by
      intro i
      rw [← pow_add]
      have hcardI : #(I i) ≤ #U := by
        have := Finset.card_le_univ (I i); rwa [hcardU] at this
      have hexp : #U ≤ (m - 1) + (#U - #(I i)) := by have := hI_le i; omega
      exact pow_le_pow_right₀ (by exact_mod_cast hℓ) hexp
    have hmul : N * flowValue F ≤ (ℓ : ℝ) ^ (m - 1) * (∑ c : U → Fin ℓ, X c) := by
      rw [hval_eq, hsumX, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hpow_le i) (hw_nn i)
      linarith
    have hpm_pos : (0 : ℝ) < (ℓ : ℝ) ^ (m - 1) := pow_pos hℓpos _
    rw [div_le_iff₀ hpm_pos]
    dsimp only [μ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    linarith
  -- Second moment `∑ c, (X c) ^ 2`.
  have hsumX2 : ∑ c : U → Fin ℓ, (X c) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) := by
    calc ∑ c : U → Fin ℓ, (X c) ^ 2
        = ∑ c : U → Fin ℓ,
            ∑ i : Fin n, ∑ j : Fin n,
              (if (∀ y ∈ I i, c y = r) then w i else 0) *
              (if (∀ y ∈ I j, c y = r) then w j else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [sq, hX_eq c, Finset.sum_mul_sum]
      _ = ∑ i : Fin n, ∑ c : U → Fin ℓ, ∑ j : Fin n,
            (if (∀ y ∈ I i, c y = r) then w i else 0) *
            (if (∀ y ∈ I j, c y = r) then w j else 0) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ c : U → Fin ℓ,
            (if (∀ y ∈ I i, c y = r) then w i else 0) *
            (if (∀ y ∈ I j, c y = r) then w j else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, w i * w j * (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hprod : ∀ c : U → Fin ℓ,
              (if (∀ y ∈ I i, c y = r) then w i else 0) *
              (if (∀ y ∈ I j, c y = r) then w j else 0) =
              w i * w j * if (∀ y ∈ I i ∪ I j, c y = r) then (1 : ℝ) else 0 := by
            intro c
            have hiff : (∀ y ∈ I i ∪ I j, c y = r) ↔
                ((∀ y ∈ I i, c y = r) ∧ (∀ y ∈ I j, c y = r)) := by
              simp [Finset.mem_union, or_imp, forall_and]
            simp only [hiff]
            split_ifs <;> simp_all
          calc ∑ c : U → Fin ℓ,
                (if (∀ y ∈ I i, c y = r) then w i else 0) *
                (if (∀ y ∈ I j, c y = r) then w j else 0)
              = ∑ c : U → Fin ℓ,
                  w i * w j * if (∀ y ∈ I i ∪ I j, c y = r) then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun c _ ↦ hprod c
            _ = w i * w j * ∑ c : U → Fin ℓ, if (∀ y ∈ I i ∪ I j, c y = r) then (1 : ℝ) else 0 :=
                (Finset.mul_sum ..).symm
            _ = w i * w j * (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) := by rw [hagree (I i ∪ I j)]
  -- Variance identity: `N * ∑ c, (X c - μ)^2 = N * ∑ c, (X c)^2 - (∑ c, X c)^2`.
  have hvar_id : N * (∑ c : U → Fin ℓ, (X c - μ) ^ 2) =
      N * (∑ c : U → Fin ℓ, (X c) ^ 2) - (∑ c : U → Fin ℓ, X c) ^ 2 := by
    have hcard_fun : (∑ _c : U → Fin ℓ, (1 : ℝ)) = N := by
      dsimp only [N]; simp
    have hexp : ∑ c : U → Fin ℓ, (X c - μ) ^ 2 =
        (∑ c : U → Fin ℓ, (X c) ^ 2) - 2 * μ * (∑ c : U → Fin ℓ, X c) + μ ^ 2 * N := by
      calc ∑ c : U → Fin ℓ, (X c - μ) ^ 2
          = ∑ c : U → Fin ℓ, ((X c) ^ 2 - 2 * μ * X c + μ ^ 2 * 1) := by
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (∑ c : U → Fin ℓ, (X c) ^ 2) - 2 * μ * (∑ c : U → Fin ℓ, X c) +
            μ ^ 2 * (∑ _c : U → Fin ℓ, (1 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = _ := by rw [hcard_fun]
    rw [hexp]
    dsimp only [μ]
    field_simp [hNpos.ne']
    ring
  -- Covariance upper bound: `∑ c, (X c - μ)^2 ≤ N * ∑ y : U, (walkLoad F y.1)^2`.
  have hvar_le : ∑ c : U → Fin ℓ, (X c - μ) ^ 2 ≤ N * ∑ y : U, (walkLoad F y.1) ^ 2 := by
    have hNvar : N * (∑ c : U → Fin ℓ, (X c - μ) ^ 2) ≤
        N * (N * ∑ y : U, (walkLoad F y.1) ^ 2) := by
      rw [hvar_id, hsumX2, hsumX, sq, Finset.sum_mul_sum, Finset.mul_sum]
      have hsub_sum :
          (∑ i : Fin n, N * ∑ j : Fin n, w i * w j * (ℓ : ℝ) ^ (#U - #(I i ∪ I j))) -
            (∑ i : Fin n, ∑ j : Fin n,
              w i * (ℓ : ℝ) ^ (#U - #(I i)) * (w j * (ℓ : ℝ) ^ (#U - #(I j)))) =
          ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * (N * (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) -
              (ℓ : ℝ) ^ (#U - #(I i)) * (ℓ : ℝ) ^ (#U - #(I j))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_sum]
      have hrhs : N * (N * ∑ y : U, (walkLoad F y.1) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            w i * w j * (N * N *
              ∑ y : U, (if y ∈ I i then (1 : ℝ) else 0) * (if y ∈ I j then (1 : ℝ) else 0)) := by
        have hwl : ∀ y : U, walkLoad F y.1 = ∑ i : Fin n, if y ∈ I i then w i else 0 := by
          intro y
          rw [walkLoad_eq_sum_fin]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [I, w]
        have hsq : ∑ y : U, (walkLoad F y.1) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n,
              w i * w j * ∑ y : U,
                (if y ∈ I i then (1 : ℝ) else 0) * (if y ∈ I j then (1 : ℝ) else 0) := by
          calc ∑ y : U, (walkLoad F y.1) ^ 2
              = ∑ y : U, ∑ i : Fin n, ∑ j : Fin n,
                  (if y ∈ I i then w i else 0) * (if y ∈ I j then w j else 0) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [sq, hwl y, Finset.sum_mul_sum]
            _ = ∑ i : Fin n, ∑ y : U, ∑ j : Fin n,
                  (if y ∈ I i then w i else 0) * (if y ∈ I j then w j else 0) := Finset.sum_comm
            _ = ∑ i : Fin n, ∑ j : Fin n, ∑ y : U,
                  (if y ∈ I i then w i else 0) * (if y ∈ I j then w j else 0) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i : Fin n, ∑ j : Fin n,
                  w i * w j * ∑ y : U,
                    (if y ∈ I i then (1 : ℝ) else 0) * (if y ∈ I j then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
        rw [hsq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrhs]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw_nn i) (hw_nn j))
      by_cases hdisj : Disjoint (I i) (I j)
      · have hcu : #(I i ∪ I j) = #(I i) + #(I j) := Finset.card_union_of_disjoint hdisj
        have hleU : #(I i) + #(I j) ≤ #U := by
          rw [← hcu]; have := Finset.card_le_univ (I i ∪ I j); rwa [hcardU] at this
        have hexp : #U + (#U - #(I i ∪ I j)) = (#U - #(I i)) + (#U - #(I j)) := by omega
        have hzero : N * (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) -
            (ℓ : ℝ) ^ (#U - #(I i)) * (ℓ : ℝ) ^ (#U - #(I j)) = 0 := by
          dsimp only [N]
          rw [← pow_add, ← pow_add, hexp, sub_self]
        rw [hzero]
        exact mul_nonneg (mul_nonneg hNpos.le hNpos.le)
          (Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity)
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨y₀, hyi, hyj⟩ := hdisj
        have h1le : (1 : ℝ) ≤ ∑ y : U,
            (if y ∈ I i then (1 : ℝ) else 0) * (if y ∈ I j then (1 : ℝ) else 0) := by
          calc (1 : ℝ)
              = (if y₀ ∈ I i then (1 : ℝ) else 0) * (if y₀ ∈ I j then (1 : ℝ) else 0) := by
                simp [hyi, hyj]
            _ ≤ ∑ y : U, (if y ∈ I i then (1 : ℝ) else 0) * (if y ∈ I j then (1 : ℝ) else 0) :=
                Finset.single_le_sum
                  (f := fun y ↦ (if y ∈ I i then (1 : ℝ) else 0) * (if y ∈ I j then (1 : ℝ) else 0))
                  (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y₀)
        have hpow_leN : (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) ≤ N :=
          pow_le_pow_right₀ (by exact_mod_cast hℓ) (Nat.sub_le _ _)
        have hsub_nn : 0 ≤ (ℓ : ℝ) ^ (#U - #(I i)) * (ℓ : ℝ) ^ (#U - #(I j)) := by positivity
        have h1 : N * (ℓ : ℝ) ^ (#U - #(I i ∪ I j)) -
            (ℓ : ℝ) ^ (#U - #(I i)) * (ℓ : ℝ) ^ (#U - #(I j)) ≤ N * N := by
          have := mul_le_mul_of_nonneg_left hpow_leN hNpos.le
          linarith
        nlinarith [mul_nonneg hNpos.le hNpos.le]
    exact le_of_mul_le_mul_left hNvar hNpos
  -- Bound `∑ y : U, (walkLoad F y.1)^2 ≤ θ * m * (flowValue F)^2`.
  have hsum_wl2 : ∑ y : U, (walkLoad F y.1) ^ 2 ≤ θ * (m : ℝ) * (flowValue F) ^ 2 := by
    have hsum_wl : ∑ y : U, walkLoad F y.1 ≤ (m : ℝ) * flowValue F := by
      have hwl : ∀ y : U, walkLoad F y.1 = ∑ i : Fin n, if y ∈ I i then w i else 0 := by
        intro y
        rw [walkLoad_eq_sum_fin]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [I, w]
      calc ∑ y : U, walkLoad F y.1
          = ∑ y : U, ∑ i : Fin n, if y ∈ I i then w i else 0 :=
            Finset.sum_congr rfl fun y _ ↦ hwl y
        _ = ∑ i : Fin n, ∑ y : U, if y ∈ I i then w i else 0 := Finset.sum_comm
        _ = ∑ i : Fin n, (#(I i) : ℝ) * w i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : (Finset.univ.filter fun y : U ↦ y ∈ I i) = I i := by ext y; simp
            rw [hfilt]
        _ ≤ ∑ i : Fin n, (m : ℝ) * w i := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hw_nn i)
            have := hI_le i
            exact_mod_cast (by omega : #(I i) ≤ m)
        _ = (m : ℝ) * flowValue F := by rw [← Finset.mul_sum, ← hval_eq]
    calc ∑ y : U, (walkLoad F y.1) ^ 2
        = ∑ y : U, walkLoad F y.1 * walkLoad F y.1 := Finset.sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ y : U, (θ * flowValue F) * walkLoad F y.1 :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_right (hlight y) (walkLoad_nonneg hnn y.1)
      _ = (θ * flowValue F) * ∑ y : U, walkLoad F y.1 := (Finset.mul_sum ..).symm
      _ ≤ (θ * flowValue F) * ((m : ℝ) * flowValue F) :=
          mul_le_mul_of_nonneg_left hsum_wl (mul_nonneg hθ hpos.le)
      _ = θ * (m : ℝ) * (flowValue F) ^ 2 := by ring
  -- Chebyshev inequality on `Bad := {c | X c < flowValue F / (2 * ℓ ^ (m - 1))}`.
  let Bad : Finset (U → Fin ℓ) :=
    Finset.univ.filter fun c : U → Fin ℓ ↦ X c < flowValue F / (2 * (ℓ : ℝ) ^ (m - 1))
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hpos (pow_pos hℓpos _)) hμ_ge
  have hbad_sq : (#Bad : ℝ) * (μ / 2) ^ 2 ≤ ∑ c : U → Fin ℓ, (X c - μ) ^ 2 := by
    have hsub : ∑ c ∈ Bad, (μ / 2) ^ 2 ≤ ∑ c ∈ Bad, (X c - μ) ^ 2 := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hlt : X c < flowValue F / (2 * (ℓ : ℝ) ^ (m - 1)) := (Finset.mem_filter.mp hc).2
      have hhalf : flowValue F / (2 * (ℓ : ℝ) ^ (m - 1)) ≤ μ / 2 := by
        have hpm_pos : (0 : ℝ) < (ℓ : ℝ) ^ (m - 1) := pow_pos hℓpos _
        calc flowValue F / (2 * (ℓ : ℝ) ^ (m - 1))
            = (flowValue F / (ℓ : ℝ) ^ (m - 1)) / 2 := by ring
          _ ≤ μ / 2 := by linarith
      have hdiff : μ / 2 ≤ μ - X c := by linarith
      have hsq' : (μ / 2) ^ 2 ≤ (μ - X c) ^ 2 := by nlinarith
      linarith [show (X c - μ) ^ 2 = (μ - X c) ^ 2 by ring]
    have hle_all : ∑ c ∈ Bad, (X c - μ) ^ 2 ≤ ∑ c : U → Fin ℓ, (X c - μ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun c ↦ sq_nonneg _
    simpa [Finset.sum_const, nsmul_eq_mul] using hsub.trans hle_all
  have hμ2_ge : (flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1))) ≤ (μ / 2) ^ 2 := by
    have hpm_pos : (0 : ℝ) < (ℓ : ℝ) ^ (m - 1) := pow_pos hℓpos _
    have hsq1 : (flowValue F / (ℓ : ℝ) ^ (m - 1)) ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hpos.le hpm_pos.le) hμ_ge 2
    have hpow2 : ((ℓ : ℝ) ^ (m - 1)) ^ 2 = (ℓ : ℝ) ^ (2 * (m - 1)) := by
      rw [← pow_mul, mul_comm]
    calc (flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1)))
        = (flowValue F / (ℓ : ℝ) ^ (m - 1)) ^ 2 / 4 := by
          rw [div_pow, hpow2]; ring
      _ ≤ μ ^ 2 / 4 := by linarith
      _ = (μ / 2) ^ 2 := by ring
  have hcomb : (#Bad : ℝ) * ((flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1)))) ≤
      N * (θ * (m : ℝ) * (flowValue F) ^ 2) := by
    calc (#Bad : ℝ) * ((flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1))))
        ≤ (#Bad : ℝ) * (μ / 2) ^ 2 := mul_le_mul_of_nonneg_left hμ2_ge (Nat.cast_nonneg _)
      _ ≤ ∑ c : U → Fin ℓ, (X c - μ) ^ 2 := hbad_sq
      _ ≤ N * ∑ y : U, (walkLoad F y.1) ^ 2 := hvar_le
      _ ≤ N * (θ * (m : ℝ) * (flowValue F) ^ 2) := mul_le_mul_of_nonneg_left hsum_wl2 hNpos.le
  have hdenom_pos : (0 : ℝ) < (flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1))) := by
    positivity
  have hfinal : (#Bad : ℝ) ≤
      (N * (θ * (m : ℝ) * (flowValue F) ^ 2)) /
        ((flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1)))) :=
    (le_div_iff₀ hdenom_pos).mpr hcomb
  have hsimp : (N * (θ * (m : ℝ) * (flowValue F) ^ 2)) /
      ((flowValue F) ^ 2 / (4 * (ℓ : ℝ) ^ (2 * (m - 1)))) =
      (4 * θ * (m : ℝ) * (ℓ : ℝ) ^ (2 * (m - 1))) * N := by
    have hfv_ne : (flowValue F) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have hpow_ne : (4 * (ℓ : ℝ) ^ (2 * (m - 1))) ≠ 0 := by positivity
    field_simp [hfv_ne, hpow_ne]
  rw [hsimp] at hfinal
  exact hfinal

end ChebyshevColoring

/-! ### Stage 4a Main Theorem: Disjoint Cluster Flows along a Length-`ℓ` Path -/

section Stage4aMain

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

private lemma getD_eq_getElem_of_lt {γ : Type*} (L : List γ) (d : γ) {k : ℕ}
    (hk : k < L.length) : L.getD k d = L[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private lemma eq_of_nodup_getElem_eq {γ : Type*} {L : List γ} (hnd : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ heq)

/-- Disentanglement flow-retention constant for parameters `(t, C₀, ℓ)`. -/
@[expose] noncomputable def disentangleCoeff (t C₀ ℓ : ℕ) : ℝ :=
  let B := 16 * 2 ^ t + 1
  let D := (2 * B) ^ ℓ
  let m := 2 * mergeKMax t C₀ D + 1
  let θ : ℝ := 1 / (8 * (m : ℝ) * (ℓ : ℝ) ^ (2 * m - 1))
  let Kflow : ℝ :=
    440 * (2 ^ t : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2
  (1 / (2 * (ℓ : ℝ) ^ (m - 1))) * (θ / (m : ℝ)) ^ ((D + 1) * m) * (1 / Kflow)

theorem disentangleCoeff_pos {t C₀ ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < disentangleCoeff t C₀ ℓ := by
  dsimp only [disentangleCoeff]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hmpos : (0 : ℝ) < ((2 * mergeKMax t C₀ ((2 * (16 * 2 ^ t + 1)) ^ ℓ) + 1 : ℕ) : ℝ) := by
    positivity
  have hdcap : (0 : ℝ) < (mergeDepthCap ((2 * (16 * 2 ^ t + 1)) ^ ℓ) : ℝ) := by
    exact_mod_cast mergeDepthCap_pos _
  have hnmax : (0 : ℝ) < (mergeNMax t C₀ ((2 * (16 * 2 ^ t + 1)) ^ ℓ) : ℝ) := by
    have h1 : 0 < mergeNMax t C₀ ((2 * (16 * 2 ^ t + 1)) ^ ℓ) :=
      lt_of_lt_of_le (mergeM_pos _ 0) (mergeM_le_mergeNMax (mergeDepthCap_pos _))
    exact_mod_cast h1
  positivity

/-- **Stage 4a Main Theorem**: from a Stage 3 bounded-overlap cluster path `P` of length `≥ D + 2`
with `D = (2 * (16 * 2^t + 1)) ^ ℓ`, extracts `ℓ + 1` pairwise distinct clusters
`Q : Fin (ℓ + 1) → Finset V` in `π`, pairwise disjoint small-cluster supports
`U : Fin ℓ → Finset (Finset V)` disjoint from all `Q r`, and `clusterCap H`-respecting
nonnegative flows `F r` from `Q r` to `Q (r + 1)` with internal clusters in `U r` and value
`≥ disentangleCoeff t C₀ ℓ * w`. -/
theorem exists_disjointClusterFlows_of_clusterPath
    {π : Finset (Finset V)} {t C₀ ℓ w : ℕ}
    (hℓ : 1 ≤ ℓ) (hw : 1 ≤ w)
    (P : List (Finset V)) (stepF : Finset V → Finset V → ClusterFlow (Finset V))
    (hP_nd : P.Nodup)
    (hP_len : (2 * (16 * 2 ^ t + 1)) ^ ℓ + 2 ≤ P.length)
    (hP_good : ∀ C ∈ P, C ∈ π ∧ w ≤ degM H C)
    (hsteps : ∀ e ∈ BuildTree.pathEdges P,
      let F := stepF e.1 e.2
      IsNonnegFlow F ∧
      (w : ℝ) ≤ (440 * (2 ^ t : ℝ) *
        (mergeDepthCap ((2 * (16 * 2 ^ t + 1)) ^ ℓ) : ℝ) *
        (mergeNMax t C₀ ((2 * (16 * 2 ^ t + 1)) ^ ℓ) : ℝ) ^ 2) * flowValue F ∧
      RespectsCap (clusterCap H) F ∧
      (∀ pw ∈ F,
        pw.1.head? = some e.1 ∧
        pw.1.getLast? = some e.2 ∧
        pw.1.Nodup ∧
        pw.1.length - 1 ≤ 2 * mergeKMax t C₀ ((2 * (16 * 2 ^ t + 1)) ^ ℓ) + 1 ∧
        (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
        (∀ c ∈ pw.1, c = e.1 ∨ c = e.2 ∨ (c ∈ π ∧ degM H c < w))))
    (hoverlap : ∀ x ∈ π, degM H x < w →
      ((BuildTree.pathEdges P).countP fun e ↦
        (stepF e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) ≤ 16 * 2 ^ t + 1) :
    ∃ (Q : Fin (ℓ + 1) → Finset V) (U : Fin ℓ → Finset (Finset V))
      (F : Fin ℓ → ClusterFlow (Finset V)),
      Function.Injective Q ∧
      (∀ r : Fin (ℓ + 1), Q r ∈ π) ∧
      (∀ r : Fin ℓ, U r ⊆ π) ∧
      (Pairwise fun r₁ r₂ : Fin ℓ ↦ Disjoint (U r₁) (U r₂)) ∧
      (∀ r : Fin ℓ, ∀ s : Fin (ℓ + 1), Q s ∉ U r) ∧
      (∀ r : Fin ℓ,
        IsNonnegFlow (F r) ∧
        disentangleCoeff t C₀ ℓ * (w : ℝ) ≤ flowValue (F r) ∧
        RespectsCap (clusterCap H) (F r) ∧
        (∀ pw ∈ F r,
          pw.1.head? = some (Q r.castSucc) ∧
          pw.1.getLast? = some (Q r.succ) ∧
          pw.1.Nodup ∧
          (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
          (∀ c ∈ pw.1, c = Q r.castSucc ∨ c = Q r.succ ∨ c ∈ U r))) := by
  classical
  let B : ℕ := 16 * 2 ^ t + 1
  let D : ℕ := (2 * B) ^ ℓ
  let m : ℕ := 2 * mergeKMax t C₀ D + 1
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hP_lenD : D + 2 ≤ P.length := hP_len
  -- Trim `P` to exact length `D + 2`, so `P0.length - 1 = D + 1`.
  let P0 : List (Finset V) := P.take (D + 2)
  have hP0_len : P0.length = D + 2 := List.length_take_of_le hP_lenD
  have hP0_nd : P0.Nodup := hP_nd.sublist (List.take_sublist _ _)
  have hP0_sub : ∀ c ∈ P0, c ∈ P := fun _ h ↦ List.mem_of_mem_take h
  have hP0_edges_sub : ∀ e ∈ BuildTree.pathEdges P0, e ∈ BuildTree.pathEdges P := by
    intro e he
    have hlt : D + 1 < P.length := by omega
    have hsplit := pathEdges_eq_take_append_drop P (D + 1) hlt
    rw [hsplit]
    exact List.mem_append_left _ he
  have hP0_overlap : ∀ x ∈ π, degM H x < w →
      ((BuildTree.pathEdges P0).countP fun e ↦
        (stepF e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) ≤ B := by
    intro x hxπ hxsm
    have hlt : D + 1 < P.length := by omega
    have hsplit := pathEdges_eq_take_append_drop P (D + 1) hlt
    have hbd := hoverlap x hxπ hxsm
    rw [hsplit, List.countP_append] at hbd
    exact (Nat.le_add_right _ _).trans hbd
  let Kflow : ℝ := 440 * (2 ^ t : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2
  have hKflow_pos : 0 < Kflow := by
    have hdcap : (0 : ℝ) < (mergeDepthCap D : ℝ) := by exact_mod_cast mergeDepthCap_pos D
    have hnmax : (0 : ℝ) < (mergeNMax t C₀ D : ℝ) := by
      have h1 : 0 < mergeNMax t C₀ D :=
        lt_of_lt_of_le (mergeM_pos _ 0) (mergeM_le_mergeNMax (mergeDepthCap_pos D))
      exact_mod_cast h1
    positivity
  let W₀ : ℝ := (w : ℝ) / Kflow
  have hW₀_pos : 0 < W₀ := div_pos (by exact_mod_cast (by omega : 0 < w)) hKflow_pos
  let θ : ℝ := 1 / (8 * (m : ℝ) * (ℓ : ℝ) ^ (2 * m - 1))
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθpos : 0 < θ := by positivity
  have hθhalf : θ ≤ 1 / 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (2 * m - 1) := one_le_pow₀ (by exact_mod_cast hℓ)
    have hden : (2 : ℝ) ≤ 8 * (m : ℝ) * (ℓ : ℝ) ^ (2 * m - 1) := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  -- Step 1: Build initial `SplitState` from `P0` and `stepF`.
  let origSupp : ℕ → Finset (Finset V) := fun j ↦
    (π.filter fun c ↦ degM H c < w).filter fun c ↦
      (stepF (P0.getD j ∅) (P0.getD (j + 1) ∅)).any fun pw ↦ decide (c ∈ pw.1)
  have hpe_get : ∀ j : ℕ, j < D + 1 →
      (P0.getD j ∅, P0.getD (j + 1) ∅) ∈ BuildTree.pathEdges P0 := by
    intro j hj
    have haux : ∀ (L : List (Finset V)) (k : ℕ), k + 1 < L.length →
        (L.getD k ∅, L.getD (k + 1) ∅) ∈ BuildTree.pathEdges L := by
      intro L
      induction L with
      | nil => intro _ hk; simp at hk
      | cons a tl ih =>
          intro k hk
          cases tl with
          | nil => simp at hk
          | cons b tl' =>
              cases k with
              | zero =>
                  rw [BuildTree.pathEdges_cons_cons]
                  exact List.mem_cons_self ..
              | succ k' =>
                  rw [BuildTree.pathEdges_cons_cons]
                  exact List.mem_cons_of_mem _ (ih k' (by simp at hk ⊢; omega))
    exact haux P0 j (by omega)
  let E₀ : List (FlowEdge V) :=
    (List.range (D + 1)).map fun j ↦
      { u := P0.getD j ∅, v := P0.getD (j + 1) ∅, color := j, hop := m,
        flow := stepF (P0.getD j ∅) (P0.getD (j + 1) ∅) }
  let hst₀ : SplitState H π P0 origSupp m W₀ := by
    refine ⟨P0.toFinset, E₀, ?_, fun c hc ↦ List.mem_toFinset.mpr hc, ?_, ?_⟩
    · intro c hc; exact (hP_good c (hP0_sub c (List.mem_toFinset.mp hc))).1
    · intro e he
      obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp he
      have hj : j < D + 1 := List.mem_range.mp hjr
      have hpe : (P0.getD j ∅, P0.getD (j + 1) ∅) ∈ BuildTree.pathEdges P0 := hpe_get j hj
      obtain ⟨hnn, hvalK, hcap, hwalk⟩ := hsteps _ (hP0_edges_sub _ hpe)
      have hj1 : j < P0.length := by omega
      have hj2 : j + 1 < P0.length := by omega
      have hget1 : P0.getD j ∅ = P0[j]'hj1 := getD_eq_getElem_of_lt P0 ∅ hj1
      have hget2 : P0.getD (j + 1) ∅ = P0[j + 1]'hj2 := getD_eq_getElem_of_lt P0 ∅ hj2
      have huP : P0.getD j ∅ ∈ P0 := hget1 ▸ List.getElem_mem hj1
      have hvP : P0.getD (j + 1) ∅ ∈ P0 := hget2 ▸ List.getElem_mem hj2
      have huv : P0.getD j ∅ ≠ P0.getD (j + 1) ∅ := by
        rw [hget1, hget2]
        intro heq
        have := eq_of_nodup_getElem_eq hP0_nd hj1 hj2 heq
        omega
      have hvalW : W₀ ≤ flowValue (stepF (P0.getD j ∅) (P0.getD (j + 1) ∅)) := by
        dsimp only [W₀]; rw [div_le_iff₀ hKflow_pos]; linarith
      refine ⟨List.mem_toFinset.mpr huP, List.mem_toFinset.mpr hvP, huv,
        by dsimp only; omega, hm, le_rfl,
        hnn, hvalW, hcap, fun pw hpw ↦ ?_, ?_, ?_⟩
      · obtain ⟨hh, hl, hnd, hlen, hadj, hmem⟩ := hwalk pw hpw
        refine ⟨hh, hl, hnd, hlen, hadj, fun c hc ↦ ?_⟩
        rcases hmem c hc with h | h | ⟨hcπ, hcsm⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have hcnotP : c ∉ P0.toFinset := fun h ↦ by
            have := (hP_good c (hP0_sub c (List.mem_toFinset.mp h))).2; omega
          have hcog : c ∈ origSupp j := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hcπ, hcsm⟩,
              List.any_eq_true.mpr ⟨pw, hpw, decide_eq_true hc⟩⟩
          exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hcπ, hcnotP⟩, hcog⟩)
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Or.inl (List.mem_toFinset.mpr huP)
        · rw [Finset.mem_singleton.mp hc']; exact Or.inl (List.mem_toFinset.mpr hvP)
      · intro c hc
        rcases hc with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · intro j hj
      have hj' : j < D + 1 := by omega
      have hj1 : j < P0.length := by omega
      have hj2 : j + 1 < P0.length := by omega
      have huv : P0.getD j ∅ ≠ P0.getD (j + 1) ∅ := by
        rw [getD_eq_getElem_of_lt P0 ∅ hj1, getD_eq_getElem_of_lt P0 ∅ hj2]
        intro heq
        have := eq_of_nodup_getElem_eq hP0_nd hj1 hj2 heq
        omega
      let ej : FlowEdge V :=
        { u := P0.getD j ∅, v := P0.getD (j + 1) ∅, color := j, hop := m,
          flow := stepF (P0.getD j ∅) (P0.getD (j + 1) ∅) }
      have he_mem : ej ∈ E₀ := List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩
      exact (show (colorGraph E₀ j).Adj (P0.getD j ∅) (P0.getD (j + 1) ∅) from
        ⟨huv, ej, he_mem, rfl, Or.inl ⟨rfl, rfl⟩⟩).reachable
  -- Step 2: Run the heavy-cluster splitting loop to termination.
  have hpot0 : splitPot hst₀.E ≤ (D + 1) * m := by
    have hle_sum : splitPot E₀ = (D + 1) * (m - 1) := by
      rw [splitPot_eq_sum_map]
      dsimp only [E₀]
      rw [List.map_map]
      simp [Function.comp_def]
    have : splitPot hst₀.E = (D + 1) * (m - 1) := hle_sum
    have hle1 : (D + 1) * (m - 1) ≤ (D + 1) * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
    omega
  obtain ⟨st, hlight⟩ := exists_light_splitState hm hW₀_pos hθpos hθhalf hst₀
  let Wfin : ℝ := (θ / (m : ℝ)) ^ ((D + 1) * m) * W₀
  have hWfin_le : Wfin ≤ (θ / (m : ℝ)) ^ (splitPot hst₀.E) * W₀ := by
    have hfac_pos : 0 < θ / (m : ℝ) := div_pos hθpos hmpos
    have hfac_le1 : θ / (m : ℝ) ≤ 1 :=
      (div_le_self hθpos.le (by exact_mod_cast hm)).trans (by linarith)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hfac_pos.le hfac_le1 hpot0) hW₀_pos.le
  have hWfin_pos : 0 < Wfin := mul_pos (pow_pos (div_pos hθpos hmpos) _) hW₀_pos
  -- Step 3: Pick a simple path `R j` in `colorGraph st.E j` from `P0[j]` to `P0[j+1]` and build
  -- the bounded-degree union graph `G*` on `st.S`.
  have hex_R : ∀ j : Fin (D + 1),
      ∃ R : (colorGraph st.E j.1).Walk (P0.getD j.1 ∅) (P0.getD (j.1 + 1) ∅), R.IsPath := by
    intro j
    obtain ⟨w⟩ := st.color_reach j.1 (by omega)
    exact ⟨w.toPath.1, w.toPath.2⟩
  choose R hR_path using hex_R
  let Gstar : SimpleGraph st.S := {
    Adj a b := a ≠ b ∧ ∃ j : Fin (D + 1), s(a.1, b.1) ∈ (R j).edges
    symm := ⟨fun a b ⟨hne, j, hj⟩ ↦ ⟨hne.symm, j, by rwa [Sym2.eq_swap]⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
  }
  -- Support membership of `R j`: every vertex of `R j` is `P0[j]`, `P0[j+1]`, or in `origSupp j`.
  have hR_supp : ∀ (j : Fin (D + 1)) (v : Finset V), v ∈ (R j).support →
      v = P0.getD j.1 ∅ ∨ v = P0.getD (j.1 + 1) ∅ ∨ v ∈ origSupp j.1 := by
    intro j v hv
    by_cases h1 : v = P0.getD j.1 ∅
    · exact Or.inl h1
    · by_cases h2 : v = P0.getD (j.1 + 1) ∅
      · exact Or.inr (Or.inl h2)
      · have hex_e : ∃ u : Finset V, (colorGraph st.E j.1).Adj v u := by
          have haux : ∀ {x y : Finset V} (q : (colorGraph st.E j.1).Walk x y),
              v ∈ q.support → v ≠ y → ∃ u, (colorGraph st.E j.1).Adj v u := by
            intro x y q
            induction q with
            | nil =>
                intro hvq hne
                rw [Walk.support_nil, List.mem_singleton] at hvq
                exact (hne hvq).elim
            | cons hadj₁ q' ih =>
                intro hvq hne
                rw [Walk.support_cons, List.mem_cons] at hvq
                rcases hvq with rfl | hvq'
                · exact ⟨_, hadj₁⟩
                · exact ih hvq' hne
          exact haux (R j) hv h2
        obtain ⟨u, -, e, heE, hcol, hor⟩ := hex_e
        have hv_end : v = e.u ∨ v = e.v := by
          rcases hor with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hsupp2 := (st.edge_inv e heE).2.2.2.2.2.2.2.2.2.2.2 v hv_end
        rwa [hcol] at hsupp2
  -- Every vertex of `Gstar` has degree `≤ 2 * B`.
  have hGstar_deg : ∀ v : st.S, #(Gstar.neighborFinset v) ≤ 2 * B := by
    intro v
    let Jv : Finset (Fin (D + 1)) := Finset.univ.filter fun j : Fin (D + 1) ↦ v.1 ∈ (R j).support
    have hJv_card : #Jv ≤ B := by
      by_cases hvP : v.1 ∈ P0
      · obtain ⟨k, hk_lt, hvk⟩ := List.getElem_of_mem hvP
        have hsub : Jv ⊆ (Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 = k ∨ j.1 + 1 = k) := by
          intro j hj
          have hvR := (Finset.mem_filter.mp hj).2
          rcases hR_supp j v.1 hvR with h1 | h2 | h3
          · have hk1 : j.1 < P0.length := by omega
            rw [getD_eq_getElem_of_lt P0 ∅ hk1] at h1
            have heq := eq_of_nodup_getElem_eq hP0_nd hk1 hk_lt (h1.symm.trans hvk.symm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl heq⟩
          · have hk2 : j.1 + 1 < P0.length := by omega
            rw [getD_eq_getElem_of_lt P0 ∅ hk2] at h2
            have heq := eq_of_nodup_getElem_eq hP0_nd hk2 hk_lt (h2.symm.trans hvk.symm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr heq⟩
          · exfalso
            have hvsm : degM H v.1 < w := (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2
            have hvgd : w ≤ degM H v.1 := (hP_good v.1 (hP0_sub v.1 hvP)).2
            omega
        have hcard2 : #(Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 = k ∨ j.1 + 1 = k) ≤ 2 := by
          have h1 : #(Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 = k) ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb ↦
              Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have h2 : #(Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 + 1 = k) ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb ↦ by
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
          have hu : (Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 = k ∨ j.1 + 1 = k) =
              (Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 = k) ∪
              (Finset.univ.filter fun j : Fin (D + 1) ↦ j.1 + 1 = k) := by
            ext j; simp
          rw [hu]
          exact (Finset.card_union_le _ _).trans (by omega)
        have h2B : 2 ≤ B := by
          have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
          dsimp only [B]; omega
        exact (Finset.card_le_card hsub).trans (hcard2.trans h2B)
      · by_cases hJv_ne : Jv.Nonempty
        · obtain ⟨j₀, hj₀⟩ := hJv_ne
          have hv_orig0 : v.1 ∈ origSupp j₀.1 := by
            rcases hR_supp j₀ v.1 (Finset.mem_filter.mp hj₀).2 with h1 | h2 | h3
            · exact (hvP (h1 ▸ (getD_eq_getElem_of_lt P0 ∅ (by omega : j₀.1 < P0.length) ▸
                List.getElem_mem (by omega)))).elim
            · exact (hvP (h2 ▸ (getD_eq_getElem_of_lt P0 ∅ (by omega : j₀.1 + 1 < P0.length) ▸
                List.getElem_mem (by omega)))).elim
            · exact h3
          have hvπ : v.1 ∈ π := (Finset.mem_filter.mp (Finset.mem_filter.mp hv_orig0).1).1
          have hvsm : degM H v.1 < w := (Finset.mem_filter.mp (Finset.mem_filter.mp hv_orig0).1).2
          have hbd := hP0_overlap v.1 hvπ hvsm
          have hpe_map : BuildTree.pathEdges P0 =
              (List.range (D + 1)).map fun j ↦ (P0.getD j ∅, P0.getD (j + 1) ∅) := by
            have haux : ∀ (L : List (Finset V)),
                BuildTree.pathEdges L =
                  (List.range (L.length - 1)).map fun j ↦ (L.getD j ∅, L.getD (j + 1) ∅) := by
              intro L
              induction L with
              | nil => simp [BuildTree.pathEdges_nil]
              | cons a tl ih =>
                  cases tl with
                  | nil => simp [BuildTree.pathEdges_singleton]
                  | cons b tl' =>
                      rw [BuildTree.pathEdges_cons_cons, ih]
                      have hlen : (a :: b :: tl').length - 1 = ((b :: tl').length - 1) + 1 := by
                        simp
                      rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
                      rfl
            simpa [hP0_len] using haux P0
          rw [hpe_map, List.countP_map] at hbd
          have hcard_le : #Jv ≤ (List.range (D + 1)).countP
              (fun j ↦ (stepF (P0.getD j ∅) (P0.getD (j + 1) ∅)).any
                fun pw ↦ decide (v.1 ∈ pw.1)) := by
            rw [List.countP_eq_length_filter]
            have hnd_r : ((List.range (D + 1)).filter fun j ↦
                (stepF (P0.getD j ∅) (P0.getD (j + 1) ∅)).any
                  fun pw ↦ decide (v.1 ∈ pw.1)).Nodup := (List.nodup_range).filter _
            rw [← List.toFinset_card_of_nodup hnd_r]
            have hsub_img : Jv.image Fin.val ⊆
                ((List.range (D + 1)).filter fun j ↦
                  (stepF (P0.getD j ∅) (P0.getD (j + 1) ∅)).any
                    fun pw ↦ decide (v.1 ∈ pw.1)).toFinset := by
              intro n hn
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              rw [List.mem_toFinset, List.mem_filter]
              refine ⟨List.mem_range.mpr j.2, ?_⟩
              rcases hR_supp j v.1 (Finset.mem_filter.mp hj).2 with h1 | h2 | h3
              · exact (hvP (h1 ▸ (getD_eq_getElem_of_lt P0 ∅ (by omega : j.1 < P0.length) ▸
                  List.getElem_mem (by omega)))).elim
              · exact (hvP (h2 ▸ (getD_eq_getElem_of_lt P0 ∅ (by omega : j.1 + 1 < P0.length) ▸
                  List.getElem_mem (by omega)))).elim
              · exact (Finset.mem_filter.mp h3).2
            rw [← Finset.card_image_of_injective Jv Fin.val_injective]
            exact Finset.card_le_card hsub_img
          exact hcard_le.trans hbd
        · rw [Finset.not_nonempty_iff_eq_empty.mp hJv_ne]; simp
    have hnb_sub : Gstar.neighborFinset v ⊆
        Jv.biUnion fun j ↦ Finset.univ.filter fun u : st.S ↦ s(v.1, u.1) ∈ (R j).edges := by
      intro u hu
      obtain ⟨_, j, hj⟩ := (mem_neighborFinset Gstar v u).mp hu
      refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.fst_mem_support_of_mem_edges (R j) hj⟩
    calc #(Gstar.neighborFinset v)
        ≤ #(Jv.biUnion fun j ↦ Finset.univ.filter fun u : st.S ↦ s(v.1, u.1) ∈ (R j).edges) :=
          Finset.card_le_card hnb_sub
      _ ≤ ∑ j ∈ Jv, #(Finset.univ.filter fun u : st.S ↦ s(v.1, u.1) ∈ (R j).edges) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Jv, 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcard_img : #(Finset.univ.filter fun u : st.S ↦ s(v.1, u.1) ∈ (R j).edges) ≤
              #(Finset.univ.filter fun u : Finset V ↦ s(v.1, u) ∈ (R j).edges) := by
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            refine Finset.card_le_card fun x hx ↦ ?_
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          exact hcard_img.trans (card_neighbors_of_path_edges_le (R j) (hR_path j) v.1)
      _ = #Jv * 2 := by simp
      _ ≤ B * 2 := Nat.mul_le_mul_right 2 hJv_card
      _ = 2 * B := by ring
  -- Every `P0[i]` (`i < D + 2`) is reachable from `r₀ := P0[0]` in `Gstar`.
  have hP0_memS : ∀ i : Fin (D + 2), P0[i.1]'(by omega) ∈ st.S := fun i ↦
    st.P_sub _ (List.getElem_mem (by omega))
  let pV : Fin (D + 2) → st.S := fun i ↦ ⟨P0[i.1]'(by omega), hP0_memS i⟩
  have hpV_inj : Function.Injective pV := fun i j heq ↦ by
    have hval : P0[i.1]'(by omega) = P0[j.1]'(by omega) := congrArg Subtype.val heq
    exact Fin.ext (eq_of_nodup_getElem_eq hP0_nd (by omega) (by omega) hval)
  have hreach_pV : ∀ i : Fin (D + 2), Gstar.Reachable (pV ⟨0, by omega⟩) (pV i) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Reachable.refl _
    | succ i ih =>
        have hr_prev := ih (by omega)
        let j : Fin (D + 1) := ⟨i, by omega⟩
        have hlift_R : ∀ {x y : Finset V} (q : (colorGraph st.E j.1).Walk x y),
            (∀ e ∈ q.edges, e ∈ (R j).edges) →
            (hx : x ∈ st.S) → (hy : y ∈ st.S) →
            Gstar.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y q
          induction q with
          | nil => intro _ hx hy; exact Reachable.refl _
          | cons hadj₁ q' ihq =>
              rename_i u₁ v₁ w₁
              intro hsub hx₁ hz₁
              have hhead : s(u₁, v₁) ∈ (R j).edges :=
                hsub s(u₁, v₁) (by rw [Walk.edges_cons]; exact List.mem_cons_self ..)
              have hsub' : ∀ e' ∈ q'.edges, e' ∈ (R j).edges := fun e' he' ↦
                hsub e' (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he')
              obtain ⟨hne, e, heE, -, hor⟩ := hadj₁
              have hy₁ : v₁ ∈ st.S := by
                rcases hor with ⟨-, rfl⟩ | ⟨rfl, -⟩
                · exact (st.edge_inv e heE).2.1
                · exact (st.edge_inv e heE).1
              have hadj_g : Gstar.Adj ⟨u₁, hx₁⟩ ⟨v₁, hy₁⟩ :=
                ⟨fun h ↦ hne (congrArg Subtype.val h), j, hhead⟩
              exact hadj_g.reachable.trans (ihq hsub' hy₁ hz₁)
        have hstep := hlift_R (R j) (fun _ h ↦ h)
          (by rw [getD_eq_getElem_of_lt P0 ∅ (by omega)]; exact hP0_memS ⟨i, by omega⟩)
          (by rw [getD_eq_getElem_of_lt P0 ∅ (by omega)]; exact hP0_memS ⟨i + 1, hi⟩)
        have heq1 : (⟨P0.getD j.1 ∅, by
              rw [getD_eq_getElem_of_lt P0 ∅ (by omega)]; exact hP0_memS ⟨i, by omega⟩⟩ : st.S) =
            pV ⟨i, by omega⟩ := Subtype.ext (getD_eq_getElem_of_lt P0 ∅ (by omega))
        have heq2 : (⟨P0.getD (j.1 + 1) ∅, by
              rw [getD_eq_getElem_of_lt P0 ∅ (by omega)]; exact hP0_memS ⟨i + 1, hi⟩⟩ : st.S) =
            pV ⟨i + 1, hi⟩ := Subtype.ext (getD_eq_getElem_of_lt P0 ∅ (by omega))
        rw [heq1, heq2] at hstep
        exact hr_prev.trans hstep
  let Sreach : Finset st.S := (Finset.univ : Finset (Fin (D + 2))).image pV
  have hSreach_ok : ∀ v ∈ Sreach, Gstar.Reachable (pV ⟨0, by omega⟩) v := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hreach_pV i
  have hreach_card : (2 * B) ^ ℓ < #Sreach := by
    have hcard_img : #Sreach = D + 2 := by
      rw [Finset.card_image_of_injective _ hpV_inj, Finset.card_fin]
    rw [hcard_img]
    dsimp only [D]; omega
  have h2B2 : 2 ≤ 2 * B := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    dsimp only [B]; omega
  obtain ⟨z, qpath, hqpath, hqlen⟩ :=
    exists_path_length_of_deg_le h2B2 hℓ hGstar_deg Sreach hSreach_ok hreach_card
  -- Extract the `ℓ + 1` distinct clusters `Q` and light flows `F_light r` (`Q r → Q (r + 1)`).
  let Q : Fin (ℓ + 1) → Finset V := fun r ↦ (qpath.getVert r.1).1
  have hQ_inj : Function.Injective Q := by
    intro r₁ r₂ heq
    have hst_eq : qpath.getVert r₁.1 = qpath.getVert r₂.1 := Subtype.ext heq
    have hlen_s : qpath.support.length = ℓ + 1 := by rw [Walk.length_support, hqlen]
    have h1 : qpath.support[r₁.1]'(by omega) = qpath.getVert r₁.1 :=
      (Walk.getVert_eq_support_getElem qpath (by omega)).symm
    have h2 : qpath.support[r₂.1]'(by omega) = qpath.getVert r₂.1 :=
      (Walk.getVert_eq_support_getElem qpath (by omega)).symm
    exact Fin.ext (eq_of_nodup_getElem_eq hqpath.support_nodup (by omega) (by omega)
      (h1.trans (hst_eq.trans h2.symm)))
  have hQ_memS : ∀ r : Fin (ℓ + 1), Q r ∈ st.S := fun r ↦ (qpath.getVert r.1).2
  have hQ_memπ : ∀ r : Fin (ℓ + 1), Q r ∈ π := fun r ↦ st.S_sub (hQ_memS r)
  have hex_step : ∀ r : Fin ℓ,
      ∃ F_r : ClusterFlow (Finset V),
        IsNonnegFlow F_r ∧
        Wfin ≤ flowValue F_r ∧
        RespectsCap (clusterCap H) F_r ∧
        (∀ x ∈ π \ st.S, walkLoad F_r x ≤ θ * flowValue F_r) ∧
        (∀ pw ∈ F_r,
          pw.1.head? = some (Q r.castSucc) ∧
          pw.1.getLast? = some (Q r.succ) ∧
          pw.1.Nodup ∧
          pw.1.length - 1 ≤ m ∧
          (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
          (∀ c ∈ pw.1, c = Q r.castSucc ∨ c = Q r.succ ∨ c ∈ π \ st.S)) := by
    intro r
    have hadj : Gstar.Adj (qpath.getVert r.1) (qpath.getVert (r.1 + 1)) :=
      qpath.adj_getVert_succ (by omega)
    obtain ⟨_, j, hj_edge⟩ := hadj
    have hcg_adj : (colorGraph st.E j.1).Adj (Q r.castSucc) (Q r.succ) :=
      Walk.adj_of_mem_edges (R j) hj_edge
    obtain ⟨-, e, heE, -, hor⟩ := hcg_adj
    obtain ⟨-, -, -, -, -, hhopm, hnn, hval, hcap, hwalk, -, -⟩ := st.edge_inv e heE
    have hlight_e := hlight e heE
    rcases hor with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
    · refine ⟨e.flow, hnn, hWfin_le.trans hval, hcap, hlight_e, fun pw hpw ↦ ?_⟩
      obtain ⟨hh, hl, hnd, hlen, hadj_e, hmem⟩ := hwalk pw hpw
      refine ⟨hu_eq ▸ hh, hv_eq ▸ hl, hnd, hlen.trans hhopm, hadj_e, fun c hc ↦ ?_⟩
      rcases hmem c hc with h | h | ⟨hcS, -⟩
      · exact Or.inl (hu_eq ▸ h)
      · exact Or.inr (Or.inl (hv_eq ▸ h))
      · exact Or.inr (Or.inr hcS)
    · refine ⟨flowReverse e.flow, isNonnegFlow_reverse hnn,
        by rw [flowValue_reverse]; exact hWfin_le.trans hval,
        respectsCap_reverse hcap,
        fun x hx ↦ by rw [walkLoad_reverse, flowValue_reverse]; exact hlight_e x hx,
        fun pw hpw ↦ ?_⟩
      obtain ⟨q, hq, rfl⟩ := mem_flowReverse.mp hpw
      obtain ⟨hh, hl, hnd, hlen, hadj_e, hmem⟩ := hwalk q hq
      refine ⟨by rw [List.head?_reverse, hl, hv_eq], by rw [List.getLast?_reverse, hh, hu_eq],
        List.nodup_reverse.mpr hnd, by simpa using hlen.trans hhopm,
        fun ab hab ↦ ?_, fun c hc ↦ ?_⟩
      · rw [BuildTree.pathEdges_reverse, List.mem_map] at hab
        obtain ⟨ba, hba_rev, rfl⟩ := hab
        have hba : ba ∈ BuildTree.pathEdges q.1 := List.mem_reverse.mp hba_rev
        obtain ⟨hne, hene⟩ := hadj_e ba hba
        exact ⟨hne.symm, by rwa [edgeBetween_comm]⟩
      · rcases hmem c (List.mem_reverse.mp hc) with h | h | ⟨hcS, -⟩
        · exact Or.inr (Or.inl (hu_eq ▸ h))
        · exact Or.inl (hv_eq ▸ h)
        · exact Or.inr (Or.inr hcS)
  choose F_light hF_light using hex_step
  -- Step 4: Chebyshev finite-sum random coloring of `Uall := π \ st.S` into `Fin ℓ`.
  let Uall : Finset (Finset V) := π \ st.S
  have hbad_bound : ∀ r : Fin ℓ,
      (#(Finset.univ.filter fun c : Uall → Fin ℓ ↦
          flowValue ((F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) <
            flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1))) : ℝ) ≤
        ((ℓ : ℝ) ^ #Uall) / (2 * (ℓ : ℝ)) := by
    intro r
    obtain ⟨hnn, hval, -, hlr, hwalk⟩ := hF_light r
    have hpos : 0 < flowValue (F_light r) := lt_of_lt_of_le hWfin_pos hval
    have hint_len : ∀ pw ∈ F_light r, #(Finset.univ.filter fun y : Uall ↦ y.1 ∈ pw.1) ≤ m - 1 := by
      intro pw hpw
      obtain ⟨hh, hl, hnd, hlen, -, -⟩ := hwalk pw hpw
      have hne_end : Q r.castSucc ≠ Q r.succ :=
        hQ_inj.ne (Fin.ne_of_lt Fin.castSucc_lt_succ)
      have hu_in : Q r.castSucc ∈ pw.1.toFinset := List.mem_toFinset.mpr (List.mem_of_head? hh)
      have hv_in : Q r.succ ∈ pw.1.toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? hl)
      have hsub_img : (Finset.univ.filter fun y : Uall ↦ y.1 ∈ pw.1).image Subtype.val ⊆
          pw.1.toFinset \ {Q r.castSucc, Q r.succ} := by
        intro c hc
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2, ?_⟩
        intro hmem2
        have hnotS := (Finset.mem_sdiff.mp y.2).2
        rcases Finset.mem_insert.mp hmem2 with heq | hmem1
        · exact hnotS (heq ▸ hQ_memS r.castSucc)
        · exact hnotS ((Finset.mem_singleton.mp hmem1) ▸ hQ_memS r.succ)
      have hcard_pair : #({Q r.castSucc, Q r.succ} : Finset (Finset V)) = 2 :=
        Finset.card_pair hne_end
      have hsub_pair : ({Q r.castSucc, Q r.succ} : Finset (Finset V)) ⊆ pw.1.toFinset := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact hu_in
        · rw [Finset.mem_singleton.mp hc']; exact hv_in
      calc #(Finset.univ.filter fun y : Uall ↦ y.1 ∈ pw.1)
          = #((Finset.univ.filter fun y : Uall ↦ y.1 ∈ pw.1).image Subtype.val) :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ #(pw.1.toFinset \ {Q r.castSucc, Q r.succ}) := Finset.card_le_card hsub_img
        _ = #pw.1.toFinset - 2 := by
            rw [Finset.card_sdiff_of_subset hsub_pair, hcard_pair]
        _ = pw.1.length - 2 := by rw [List.toFinset_card_of_nodup hnd]
        _ ≤ m - 1 := by omega
    have hch := card_bad_colorings_le (U := Uall) (r := r) hℓ hm hθpos.le hnn hpos hint_len
      (fun y ↦ hlr y.1 y.2)
    have hcoeff : 4 * θ * (m : ℝ) * (ℓ : ℝ) ^ (2 * (m - 1)) = 1 / (2 * (ℓ : ℝ)) := by
      dsimp only [θ]
      have hexp : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [hexp, pow_succ]
      have h1 : (m : ℝ) ≠ 0 := hmpos.ne'
      have h2 : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
      have h3 : (ℓ : ℝ) ^ (2 * (m - 1)) ≠ 0 := pow_ne_zero _ h2
      field_simp [h1, h2, h3]
      ring
    rw [hcoeff] at hch
    have hrhs : 1 / (2 * (ℓ : ℝ)) * (ℓ : ℝ) ^ #Uall = ((ℓ : ℝ) ^ #Uall) / (2 * (ℓ : ℝ)) := by ring
    linarith
  have hex_col : ∃ c : Uall → Fin ℓ, ∀ r : Fin ℓ,
      flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1)) ≤
        flowValue ((F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) := by
    let BadAll : Finset (Uall → Fin ℓ) :=
      Finset.univ.biUnion fun r : Fin ℓ ↦
        Finset.univ.filter fun c : Uall → Fin ℓ ↦
          flowValue ((F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) <
            flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1))
    have hcard_bad : (#BadAll : ℝ) < (Fintype.card (Uall → Fin ℓ) : ℝ) := by
      have hle1 : (#BadAll : ℝ) ≤ ∑ r : Fin ℓ,
          (#(Finset.univ.filter fun c : Uall → Fin ℓ ↦
            flowValue ((F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) <
              flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1))) : ℝ) := by
        have hnat : #BadAll ≤ ∑ r : Fin ℓ,
            #(Finset.univ.filter fun c : Uall → Fin ℓ ↦
              flowValue ((F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) <
                flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1))) := Finset.card_biUnion_le
        calc (#BadAll : ℝ)
            ≤ ((∑ r : Fin ℓ,
                #(Finset.univ.filter fun c : Uall → Fin ℓ ↦
                  flowValue ((F_light r).filter fun pw ↦
                      decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) <
                    flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1))) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
          _ = _ := by push_cast; rfl
      have hle2 : (∑ r : Fin ℓ,
          (#(Finset.univ.filter fun c : Uall → Fin ℓ ↦
            flowValue ((F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → c y = r)) <
              flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1))) : ℝ)) ≤
          ((ℓ : ℝ) ^ #Uall) / 2 := by
        calc _ ≤ ∑ _r : Fin ℓ, ((ℓ : ℝ) ^ #Uall) / (2 * (ℓ : ℝ)) :=
              Finset.sum_le_sum fun r _ ↦ hbad_bound r
          _ = (ℓ : ℝ) * (((ℓ : ℝ) ^ #Uall) / (2 * (ℓ : ℝ))) := by simp
          _ = ((ℓ : ℝ) ^ #Uall) / 2 := by field_simp [hℓpos.ne']
      have htot : (Fintype.card (Uall → Fin ℓ) : ℝ) = (ℓ : ℝ) ^ #Uall := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        push_cast; rfl
      have hpos_tot : (0 : ℝ) < (ℓ : ℝ) ^ #Uall := pow_pos hℓpos _
      linarith
    have hlt_nat : #BadAll < #(Finset.univ : Finset (Uall → Fin ℓ)) := by
      rw [Finset.card_univ]; exact_mod_cast hcard_bad
    obtain ⟨c, -, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
    refine ⟨c, fun r ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hcnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
  obtain ⟨col, hcol⟩ := hex_col
  let U : Fin ℓ → Finset (Finset V) := fun r ↦
    (Finset.univ.filter fun y : Uall ↦ col y = r).image Subtype.val
  let F_out : Fin ℓ → ClusterFlow (Finset V) := fun r ↦
    (F_light r).filter fun pw ↦ decide (∀ y : Uall, y.1 ∈ pw.1 → col y = r)
  refine ⟨Q, U, F_out, hQ_inj, hQ_memπ, ?_, ?_, ?_, ?_⟩
  · intro r c hc
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_sdiff.mp y.2).1
  · intro r₁ r₂ hne
    refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hc2
    have hyeq : y₁ = y₂ := Subtype.ext heq.symm
    subst hyeq
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  · intro r s hmem
    obtain ⟨y, -, heq⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_sdiff.mp y.2).2 (heq.symm ▸ hQ_memS s)
  · intro r
    obtain ⟨hnn, hval, hcap, -, hwalk⟩ := hF_light r
    refine ⟨isNonnegFlow_filter hnn _, ?_, respectsCap_filter hnn hcap _, fun pw hpw ↦ ?_⟩
    · have h1 := hcol r
      have h2 : Wfin / (2 * (ℓ : ℝ) ^ (m - 1)) ≤ flowValue (F_light r) / (2 * (ℓ : ℝ) ^ (m - 1)) :=
        div_le_div_of_nonneg_right hval (by positivity)
      have h3 : disentangleCoeff t C₀ ℓ * (w : ℝ) = Wfin / (2 * (ℓ : ℝ) ^ (m - 1)) := by
        dsimp only [disentangleCoeff, Wfin, W₀, θ, Kflow, m, D, B]
        ring
      linarith
    · have hpw_l : pw ∈ F_light r := (List.mem_filter.mp hpw).1
      have hcol_pw : ∀ y : Uall, y.1 ∈ pw.1 → col y = r :=
        of_decide_eq_true (List.mem_filter.mp hpw).2
      obtain ⟨hh, hl, hnd, -, hadj_e, hmem⟩ := hwalk pw hpw_l
      refine ⟨hh, hl, hnd, hadj_e, fun c hc ↦ ?_⟩
      rcases hmem c hc with h | h | hcU
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_image.mpr
          ⟨⟨c, hcU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_pw ⟨c, hcU⟩ hc⟩, rfl⟩))

end Stage4aMain

end GridDisentangle

end Papers.arxiv_2407_07051.ExcludedGrid
