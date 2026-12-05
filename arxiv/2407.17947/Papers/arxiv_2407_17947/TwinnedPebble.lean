module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.ProverDelayerGame

/-!
# Twinned Graphs and Blocking Pebble Game Transfer

This module formalizes Section 4 and Appendix B of `arXiv:2407.17947`:

- **Claim `claim: respect`** and **Lemma `lem: spoiler_win`**: if `k ≥ 3` and `G, H` have no
  connected twins, then Spoiler winning the `r`-round `k`-pebble game on `G, H` implies Spoiler
  wins the `(r + 1)`-round `k`-pebble game on `X(G), X(H)` (equivalently `G ≄^{k, r} H →
  X(G) ≄^{k, r+1} X(H)`).
- **Corollary `cor: spoiler_win`**: lifting `k`-narrow refutation depth from `ISO(G, H)` to
  `ISO(X(G), X(H))`.
- **Claim `claim: witness_implies_points`** and **Lemma `lem:duplicator-blocking-to-delayer`**:
  if `k ≥ 2` and `G ≃_B^{k, r} H`, then Delayer has an `r`-point strategy in the `k`-narrow
  Prover–Delayer game on `X(G), X(H)`.
- **Theorem `cor: block_to_lb`**: for `k ≥ 1`, if `G ≃_B^{k+1, r} H`, then every `k`-narrow
  tree-like resolution refutation of `ISO(X(G), X(H))` has size at least `2 ^ r`.

## Main results

- `Papers.arxiv_2407_17947.spoilerPebbleWins_twinned` (Lemma `lem: spoiler_win`)
- `Papers.arxiv_2407_17947.not_foEquiv_twinned` (Lemma `lem: spoiler_win` in `L_{k, r}` form)
- `Papers.arxiv_2407_17947.cor_spoiler_win` (Corollary `cor: spoiler_win`)
- `Papers.arxiv_2407_17947.duplicator_blocking_to_delayer`
  (Lemma `lem:duplicator-blocking-to-delayer`)
- `Papers.arxiv_2407_17947.block_to_lb` (Theorem `cor: block_to_lb`)
-/

public section

namespace Papers.arxiv_2407_17947

open Cslib.Logic.PL

/-! ### Claim `claim: respect` and Lemma `lem: spoiler_win` -/

section SpoilerTwinned

variable {V W : Type*}

/-- **Claim `claim: respect`** (`arXiv:2407.17947`, Appendix B):
in the `k`-pebble game (`k ≥ 3`) on `X(G), X(H)` where `H` has no connected twins, if two pebbles
`p, q` sit on twin copies of the same vertex `v` in `X(G)` while their counterparts in `X(H)` do
not form a twin pair, then Spoiler wins in at most `1` round. -/
theorem claim_respect {k : ℕ} (hk : 3 ≤ k) {G : ColoredGraph V} {H : ColoredGraph W}
    (hH : H.NoConnectedTwins) {P : PebblePos k (V × Bool) (W × Bool)} {p q : Fin k}
    {x₁ x₂ : V × Bool} {y₁ y₂ : W × Bool}
    (hp : P p = some (x₁, y₁)) (hq : P q = some (x₂, y₂))
    (hx_orig : x₁.1 = x₂.1) (hx_ne : x₁.2 ≠ x₂.2)
    (hy_not_twin : ¬ (y₁.1 = y₂.1 ∧ y₁.2 ≠ y₂.2)) :
    SpoilerPebbleWins G.twinned H.twinned 1 P := by
  rw [spoilerPebbleWins_iff]
  intro hdup
  have hiso : IsPartialIso G.twinned H.twinned P := hdup.partialIso
  have hpair := hiso.pair_iff hp hq
  have hxne : x₁ ≠ x₂ := fun h ↦ hx_ne (congrArg Prod.snd h)
  have hyne : y₁ ≠ y₂ := fun h ↦ hxne (hpair.1.2 h)
  have hy_orig_ne : y₁.1 ≠ y₂.1 := by
    intro h1
    apply hy_not_twin
    refine ⟨h1, fun h2 ↦ hyne (Prod.ext h1 h2)⟩
  have hadjX : G.twinned.Adj x₁ x₂ :=
    (ColoredGraph.twinned_adj_iff G x₁ x₂).2 (Or.inr ⟨hx_orig, hx_ne⟩)
  have hadjY : H.twinned.Adj y₁ y₂ := hpair.2.1 hadjX
  have hadjH : H.Adj y₁.1 y₂.1 := by
    rcases (ColoredGraph.twinned_adj_iff H y₁ y₂).1 hadjY with h | ⟨h1, _⟩
    · exact h
    · exact absurd h1 hy_orig_ne
  -- Since `H` has no connected twins, `y₁.1` and `y₂.1` are not twins
  have hw_ex : ∃ w : W, w ≠ y₁.1 ∧ w ≠ y₂.1 ∧ ¬ (H.Adj y₁.1 w ↔ H.Adj y₂.1 w) := by
    by_contra hno
    push Not at hno
    exact (ColoredGraph.noConnectedTwins_iff H).1 hH y₁.1 y₂.1
      ⟨⟨hy_orig_ne, fun w h1 h2 ↦ hno w h1 h2⟩, hadjH⟩
  obtain ⟨w, hw1, hw2, hwiff⟩ := hw_ex
  -- Pick a third pebble index `o ∉ {p, q}` using `k ≥ 3`
  have ho_ex : ∃ o : Fin k, o ≠ p ∧ o ≠ q := by
    have hcard : ({p, q} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    have hne : (Finset.univ \ ({p, q} : Finset (Fin k))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨o, ho⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at ho
    exact ⟨o, ho.1, ho.2⟩
  obtain ⟨o, hop, hoq⟩ := ho_ex
  -- Spoiler places pebble `o` in `X(H)` on `(w, false)`
  obtain ⟨z, hz⟩ := hdup.moveRight o (w, false)
  have hiso' : IsPartialIso G.twinned H.twinned (P.place o z (w, false)) := hz.partialIso
  have hp' : (P.place o z (w, false)) p = some (x₁, y₁) := by
    simp [PebblePos.place_apply, Function.update_of_ne hop.symm, hp]
  have hq' : (P.place o z (w, false)) q = some (x₂, y₂) := by
    simp [PebblePos.place_apply, Function.update_of_ne hoq.symm, hq]
  have ho' : (P.place o z (w, false)) o = some (z, (w, false)) := by
    simp [PebblePos.place_apply]
  have hp_o := hiso'.pair_iff hp' ho'
  have hq_o := hiso'.pair_iff hq' ho'
  have hzw1 : y₁ ≠ (w, false) := fun h ↦ hw1 (congrArg Prod.fst h).symm
  have hzw2 : y₂ ≠ (w, false) := fun h ↦ hw2 (congrArg Prod.fst h).symm
  have hzx1 : x₁ ≠ z := fun h ↦ hzw1 (hp_o.1.1 h)
  have hzx2 : x₂ ≠ z := fun h ↦ hzw2 (hq_o.1.1 h)
  have hzx_orig : x₁.1 ≠ z.1 := by
    intro h1
    by_cases h1z : x₁.2 = z.2
    · exact hzx1 (Prod.ext h1 h1z)
    · have h2z : x₂.2 = z.2 := by
        cases h1' : x₁.2 <;> cases h2' : x₂.2 <;> cases hz' : z.2 <;>
          simp only [h1', h2', hz', Bool.true_eq_false, Bool.false_eq_true] at h1z hx_ne ⊢ <;>
          contradiction
      exact hzx2 (Prod.ext (hx_orig.symm.trans h1) h2z)
  have hzx_orig2 : x₂.1 ≠ z.1 := hx_orig ▸ hzx_orig
  have hadj1 : G.twinned.Adj x₁ z ↔ G.Adj x₁.1 z.1 := by
    simp [ColoredGraph.twinned_adj_iff, hzx_orig]
  have hadj2 : G.twinned.Adj x₂ z ↔ G.Adj x₂.1 z.1 := by
    simp [ColoredGraph.twinned_adj_iff, hzx_orig2]
  have hadjY1 : H.twinned.Adj y₁ (w, false) ↔ H.Adj y₁.1 w := by
    simp [ColoredGraph.twinned_adj_iff, hw1.symm]
  have hadjY2 : H.twinned.Adj y₂ (w, false) ↔ H.Adj y₂.1 w := by
    simp [ColoredGraph.twinned_adj_iff, hw2.symm]
  apply hwiff
  rw [← hadjY1, ← hp_o.2, hadj1, hx_orig, ← hadj2, hq_o.2, hadjY2]

/-- Project a pebble position on `X(G), X(H)` to `G, H` via `X⁻¹`. -/
private def projTwinPos {k : ℕ} (P : PebblePos k (V × Bool) (W × Bool)) : PebblePos k V W :=
  fun i ↦ (P i).map fun xy ↦ (xy.1.1, xy.2.1)

private theorem projTwinPos_place {k : ℕ} (P : PebblePos k (V × Bool) (W × Bool))
    (p : Fin k) (x : V × Bool) (y : W × Bool) :
    projTwinPos (P.place p x y) = (projTwinPos P).place p x.1 y.1 := by
  ext i
  by_cases hip : i = p <;> simp [projTwinPos, PebblePos.place_apply, hip]

/-- Inductive core of **Lemma `lem: spoiler_win`**: if Spoiler wins in `r` rounds from `X⁻¹(P)`
in `G, H`, then Spoiler wins in `r + 1` rounds from `P` in `X(G), X(H)`. -/
private theorem spoilerPebbleWins_twinned_aux {k : ℕ} (hk : 3 ≤ k)
    {G : ColoredGraph V} {H : ColoredGraph W}
    (hG : G.NoConnectedTwins) (hH : H.NoConnectedTwins) :
    ∀ {r : ℕ} {P : PebblePos k (V × Bool) (W × Bool)},
      SpoilerPebbleWins G H r (projTwinPos P) →
      SpoilerPebbleWins G.twinned H.twinned (r + 1) P
  | 0, P, hS => by
    -- `projTwinPos P` is not a partial isomorphism
    rw [spoilerPebbleWins_iff]
    intro hdup
    have hiso : IsPartialIso G.twinned H.twinned P := hdup.partialIso
    apply spoilerPebbleWins_iff.1 hS
    rw [duplicatorPebbleWins_zero, isPartialIso_iff]
    refine ⟨fun i u v hi ↦ ?_, fun i j u₁ v₁ u₂ v₂ hi hj ↦ ?_⟩
    · cases hPi : P i with
      | none => simp [projTwinPos, hPi] at hi
      | some xy =>
        simp only [projTwinPos, hPi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
        have hc := hiso.color_eq hPi
        simpa [hi.1, hi.2] using hc
    · cases hPi : P i with
      | none => simp [projTwinPos, hPi] at hi
      | some xy₁ =>
        cases hPj : P j with
        | none => simp [projTwinPos, hPj] at hj
        | some xy₂ =>
          simp only [projTwinPos, hPi, hPj, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hi hj
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨rfl, rfl⟩ := hj
          have hpair := hiso.pair_iff hPi hPj
          have heq_orig : xy₁.1.1 = xy₂.1.1 ↔ xy₁.2.1 = xy₂.2.1 := by
            constructor
            · intro h1
              by_cases h2 : xy₁.1.2 = xy₂.1.2
              · have hx : xy₁.1 = xy₂.1 := Prod.ext h1 h2
                exact congrArg Prod.fst (hpair.1.1 hx)
              · by_contra hy1
                exact spoilerPebbleWins_iff.1
                  (claim_respect hk hH hPi hPj h1 h2 (fun ⟨h, _⟩ ↦ hy1 h)) hdup
            · intro h1
              by_cases h2 : xy₁.2.2 = xy₂.2.2
              · have hy : xy₁.2 = xy₂.2 := Prod.ext h1 h2
                exact congrArg Prod.fst (hpair.1.2 hy)
              · by_contra hx1
                have hdupS := hdup.symm
                have hPiS : (fun t ↦ (P t).map Prod.swap) i = some (xy₁.2, xy₁.1) := by
                  dsimp only; rw [hPi]; rfl
                have hPjS : (fun t ↦ (P t).map Prod.swap) j = some (xy₂.2, xy₂.1) := by
                  dsimp only; rw [hPj]; rfl
                exact spoilerPebbleWins_iff.1
                  (claim_respect hk hG hPiS hPjS h1 h2 (fun ⟨h, _⟩ ↦ hx1 h)) hdupS
          refine ⟨heq_orig, ?_⟩
          by_cases h1 : xy₁.1.1 = xy₂.1.1
          · have h2 : xy₁.2.1 = xy₂.2.1 := heq_orig.1 h1
            rw [h1, h2]
            simp [ColoredGraph.adj_irrefl]
          · have h2 : xy₁.2.1 ≠ xy₂.2.1 := fun h ↦ h1 (heq_orig.2 h)
            have hA := hpair.2
            simp only [ColoredGraph.twinned_adj_iff, h1, h2, false_and, or_false] at hA
            exact hA
  | r + 1, P, hS => by
    by_cases hiso : IsPartialIso G H (projTwinPos P)
    · have hmove :
          (∃ (p : Fin k) (u : V), ∀ v : W, SpoilerPebbleWins G H r ((projTwinPos P).place p u v)) ∨
          (∃ (p : Fin k) (v : W), ∀ u : V,
            SpoilerPebbleWins G H r ((projTwinPos P).place p u v)) := by
        by_contra hno
        push Not at hno
        refine spoilerPebbleWins_iff.1 hS (duplicatorPebbleWins_succ.2 ⟨hiso, fun p u ↦ ?_,
          fun p v ↦ ?_⟩)
        · obtain ⟨v, hv⟩ := hno.1 p u
          exact ⟨v, by simpa [spoilerPebbleWins_iff] using hv⟩
        · obtain ⟨u, hu⟩ := hno.2 p v
          exact ⟨u, by simpa [spoilerPebbleWins_iff] using hu⟩
      rw [spoilerPebbleWins_iff]
      intro hdup
      rcases hmove with ⟨p, u, hp⟩ | ⟨p, v, hp⟩
      · obtain ⟨y, hy⟩ := hdup.moveLeft p (u, false)
        have hS' : SpoilerPebbleWins G H r (projTwinPos (P.place p (u, false) y)) := by
          rw [projTwinPos_place]; exact hp y.1
        exact spoilerPebbleWins_iff.1 (spoilerPebbleWins_twinned_aux hk hG hH hS') hy
      · obtain ⟨x, hx⟩ := hdup.moveRight p (v, false)
        have hS' : SpoilerPebbleWins G H r (projTwinPos (P.place p x (v, false))) := by
          rw [projTwinPos_place]; exact hp x.1
        exact spoilerPebbleWins_iff.1 (spoilerPebbleWins_twinned_aux hk hG hH hS') hx
    · rw [spoilerPebbleWins_iff]
      intro hdup
      have hS0 : SpoilerPebbleWins G H 0 (projTwinPos P) := by
        rw [spoilerPebbleWins_iff, duplicatorPebbleWins_zero]; exact hiso
      exact spoilerPebbleWins_iff.1
        (spoilerPebbleWins_twinned_aux hk hG hH (r := 0) hS0) (hdup.mono (by omega))

/-- **Lemma `lem: spoiler_win` (pebble-game form)** (`arXiv:2407.17947`, Section 4):
for `k ≥ 3` and colored graphs `G, H` without connected twins, if Spoiler wins the `r`-round
`k`-pebble game on `G, H`, then Spoiler wins the `(r + 1)`-round `k`-pebble game on
`X(G), X(H)`. -/
theorem spoilerPebbleWins_twinned {k r : ℕ} (hk : 3 ≤ k)
    {G : ColoredGraph V} {H : ColoredGraph W}
    (hG : G.NoConnectedTwins) (hH : H.NoConnectedTwins)
    (hS : SpoilerPebbleWins G H r (PebblePos.empty (k := k))) :
    SpoilerPebbleWins G.twinned H.twinned (r + 1) (PebblePos.empty (k := k)) := by
  have hemp : projTwinPos (PebblePos.empty (k := k) (V := V × Bool) (W := W × Bool)) =
      PebblePos.empty := by
    ext i; rfl
  exact spoilerPebbleWins_twinned_aux hk hG hH (hemp.symm ▸ hS)

/-- **Lemma `lem: spoiler_win` (`L_{k, r}`-equivalence form)** (`arXiv:2407.17947`, Section 4):
if `k ≥ 3` and `G, H` are finite nonempty colored graphs without connected twins such that
`¬ FOEquiv k r G H`, then `¬ FOEquiv k (r + 1) G.twinned H.twinned`. -/
theorem not_foEquiv_twinned [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {k r : ℕ} (hk : 3 ≤ k) {G : ColoredGraph V} {H : ColoredGraph W}
    (hG : G.NoConnectedTwins) (hH : H.NoConnectedTwins) (h : ¬ FOEquiv k r G H) :
    ¬ FOEquiv k (r + 1) G.twinned H.twinned := by
  rw [foEquiv_iff_duplicatorPebbleWins] at h ⊢
  exact spoilerPebbleWins_iff.1 (spoilerPebbleWins_twinned hk hG hH (spoilerPebbleWins_iff.2 h))

/-- **Corollary `cor: spoiler_win`** (`arXiv:2407.17947`, Section 4):
for `k ≥ 2` and finite nonempty colored graphs `G, H` with matching color sets (`[] ∉ isoCNF G H`)
and no connected twins, a `k`-narrow color-clause resolution refutation of `ISO(G, H)` of depth
`d` yields a `k`-narrow color-clause resolution refutation of `ISO(X(G), X(H))` of depth `d + 1`. -/
theorem cor_spoiler_win [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] {k d : ℕ} (hk : 2 ≤ k)
    {G : ColoredGraph V} {H : ColoredGraph W}
    (hG : G.NoConnectedTwins) (hH : H.NoConnectedTwins)
    (hnoEmpty : [] ∉ isoCNF G H)
    (hder : NarrowDerives (isoCNF G H) (IsColorClause G H) k d []) :
    NarrowDerives (isoCNF G.twinned H.twinned) (IsColorClause G.twinned H.twinned) k (d +
      1) [] := by
  have hS : SpoilerPebbleWins G H d (PebblePos.empty (k := k + 1)) :=
    ((logic_equiv_colorNarrow (k := k + 1) (by omega) hnoEmpty).2).2 hder
  have hS' := spoilerPebbleWins_twinned (k := k + 1) (by omega) hG hH hS
  exact logic_equiv_pebble_to_narrow (k := k + 1) (by omega) hS'

end SpoilerTwinned

/-! ### Lemma `lem:duplicator-blocking-to-delayer` and Theorem `cor: block_to_lb` -/

section DuplicatorToDelayer

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The twin-bijection parity of a pair `((u, a), (v, b))`: `false` for the identity twin map
`(u, i) ↦ (v, i)` and `true` for the swap twin map `(u, i) ↦ (v, !i)`. -/
private def twinParity (x : (V × Bool) × (W × Bool)) : Bool :=
  xor x.1.2 x.2.2

/-- Origin pair `(u, v)` of a variable `((u, a), (v, b))` of `ISO(X(G), X(H))`. -/
private def twinOrigins (x : (V × Bool) × (W × Bool)) : V × W :=
  (x.1.1, x.2.1)

/-- `x` is a **point variable** in position `σ`: `σ x = some false` and `x` is the unique
assigned variable in `σ` with origins `twinOrigins x`. -/
private def IsPointVar (σ : PartialAssign (V × Bool) (W × Bool))
    (x : (V × Bool) × (W × Bool)) : Prop :=
  σ x = some false ∧
    ∀ y : (V × Bool) × (W × Bool), (σ y).isSome → twinOrigins y = twinOrigins x → y = x

/-- Strengthened witness invariant for **Claim `claim: witness_implies_points`** and
**Lemma `lem:duplicator-blocking-to-delayer`**:
`(P, par)` witnesses `(σ, pts)` for `r` rounds if:
1. Every `x ∈ pts` is a point variable in `σ`.
2. Placed pebbles in `P` sit on pairwise distinct vertex pairs `(u, v)`.
3. Every placed pebble in `P` has some variable `x ∈ assignDom σ` with `twinOrigins x = (u, v)`
   and `x ∉ pts`.
4. Whenever `P i = some (u, v, .regular)`, every `x ∈ assignDom σ` with `twinOrigins x = (u, v)`
   agrees with the twin-bijection parity `par u v`: `σ x = some (decide (twinParity x = par u v))`.
5. Every `x` with `σ x = some true` has a regular pebble in `P` on `twinOrigins x`.
6. Every `x` with `σ x = some false` and `x ∉ pts` has a pebble in `P` (regular or blocking)
   on `twinOrigins x`.
7. Duplicator wins `r` rounds of the `k`-pebble game with blocking on `G, H` from `P`. -/
private structure TwinWitness {k : ℕ} (G : ColoredGraph V) (H : ColoredGraph W)
    (σ : PartialAssign (V × Bool) (W × Bool)) (pts : Finset ((V × Bool) × (W × Bool)))
    (r : ℕ) where
  pos : BlockingPos k V W
  par : V → W → Bool
  pts_point : ∀ x ∈ pts, IsPointVar σ x
  pos_inj : ∀ i j u₁ v₁ m₁ u₂ v₂ m₂,
    pos i = some (u₁, v₁, m₁) → pos j = some (u₂, v₂, m₂) → (u₁, v₁) = (u₂, v₂) → i = j
  pos_dom : ∀ i u v m, pos i = some (u, v, m) →
    ∃ x, (σ x).isSome ∧ x ∉ pts ∧ twinOrigins x = (u, v)
  reg_par : ∀ i u v, pos i = some (u, v, .regular) →
    ∀ x, (σ x).isSome → twinOrigins x = (u, v) →
      σ x = some (decide (twinParity x = par u v))
  one_reg : ∀ x, σ x = some true → ∃ i, pos i = some (x.1.1, x.2.1, .regular)
  zero_peb : ∀ x, σ x = some false → x ∉ pts →
    ∃ i m, pos i = some (x.1.1, x.2.1, m)
  dup_wins : DuplicatorBlockingWins G H r pos

/-- The number of placed pebbles in `W'.pos` is at most
`((assignDom σ \ pts).image twinOrigins).card ≤ (assignDom σ \ pts).card`. -/
private theorem TwinWitness.card_placed_le_image {k : ℕ} {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign (V × Bool) (W × Bool)} {pts : Finset ((V × Bool) × (W × Bool))}
    {r : ℕ} (W' : TwinWitness (k := k) G H σ pts r) :
    (Finset.univ.filter fun i : Fin k ↦ (W'.pos i).isSome).card ≤
      ((assignDom σ \ pts).image twinOrigins).card := by
  classical
  let placed := Finset.univ.filter fun i : Fin k ↦ (W'.pos i).isSome
  have hcardA : placed.card = placed.attach.card := (Finset.card_attach (s := placed)).symm
  rw [hcardA]
  let g : {i : Fin k // i ∈ placed} → V × W := fun ⟨i, hi⟩ ↦
    let h := (Finset.mem_filter.1 hi).2
    (((W'.pos i).get h).1, ((W'.pos i).get h).2.1)
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · rintro ⟨i, hi⟩ _
    have hsome : (W'.pos i).isSome := (Finset.mem_filter.1 hi).2
    set val := (W'.pos i).get hsome
    obtain ⟨x, hxdom, hxpts, hxorig⟩ :=
      W'.pos_dom i val.1 val.2.1 val.2.2 (Option.some_get hsome).symm
    exact Finset.mem_image.2 ⟨x, Finset.mem_sdiff.2 ⟨mem_assignDom.2 hxdom, hxpts⟩, hxorig⟩
  · rintro ⟨i, hi⟩ _ ⟨j, hj⟩ _ heq
    apply Subtype.ext
    have hsi : (W'.pos i).isSome := (Finset.mem_filter.1 hi).2
    have hsj : (W'.pos j).isSome := (Finset.mem_filter.1 hj).2
    set vi := (W'.pos i).get hsi
    set vj := (W'.pos j).get hsj
    exact W'.pos_inj i j vi.1 vi.2.1 vi.2.2 vj.1 vj.2.1 vj.2.2
      (Option.some_get hsi).symm (Option.some_get hsj).symm heq

/-- If `((assignDom σ \ pts).image twinOrigins).card < k`, there is an unplaced pebble
`p : Fin k`. -/
private theorem TwinWitness.exists_free_pebble {k : ℕ} {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign (V × Bool) (W × Bool)} {pts : Finset ((V × Bool) × (W × Bool))}
    {r : ℕ} (W' : TwinWitness (k := k) G H σ pts r)
    (hlt : ((assignDom σ \ pts).image twinOrigins).card < k) :
    ∃ p : Fin k, W'.pos p = none := by
  classical
  let placed := Finset.univ.filter fun i : Fin k ↦ (W'.pos i).isSome
  have hlt' : placed.card < k := lt_of_le_of_lt W'.card_placed_le_image hlt
  have hne : (Finset.univ \ placed).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, placed, Finset.mem_filter,
    Option.isSome_iff_ne_none, not_not] at hp
  exact ⟨p, hp⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- Placing a pebble at `p` on an unoccupied pair `(u, v)` preserves `pos_inj`. -/
private theorem TwinWitness.pos_inj_place {k : ℕ} {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign (V × Bool) (W × Bool)} {pts : Finset ((V × Bool) × (W × Bool))}
    {r : ℕ} (W' : TwinWitness (k := k) G H σ pts r)
    {p : Fin k} {u : V} {v : W} {mk : PebbleMark}
    (hno : ¬ ∃ i m, W'.pos i = some (u, v, m)) :
    ∀ i j u₁ v₁ m₁ u₂ v₂ m₂,
      (W'.pos.place p u v mk) i = some (u₁, v₁, m₁) →
      (W'.pos.place p u v mk) j = some (u₂, v₂, m₂) →
      (u₁, v₁) = (u₂, v₂) → i = j := by
  intro i j u₁ v₁ m₁ u₂ v₂ m₂ hi hj heq
  by_cases hip : i = p <;> by_cases hjp : j = p
  · exact hip.trans hjp.symm
  · subst hip
    simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
      Prod.mk.injEq] at hi
    simp only [BlockingPos.place_apply, Function.update_of_ne hjp] at hj
    obtain ⟨rfl, rfl, _⟩ := hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact absurd ⟨j, m₂, hj⟩ hno
  · subst hjp
    simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
      Prod.mk.injEq] at hj
    simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
    obtain ⟨rfl, rfl, _⟩ := hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact absurd ⟨i, m₁, hi⟩ hno
  · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
    simp only [BlockingPos.place_apply, Function.update_of_ne hjp] at hj
    exact W'.pos_inj i j u₁ v₁ m₁ u₂ v₂ m₂ hi hj heq

/-- Updating a partial assignment of size `≤ k - 1` yields size `≤ k`. -/
private theorem card_assignDom_update_le {k : ℕ} (hk : 1 ≤ k)
    {σ : PartialAssign (V × Bool) (W × Bool)} (hcard : (assignDom σ).card ≤ k - 1)
    (x : (V × Bool) × (W × Bool)) (b : Bool) :
    (assignDom (Function.update σ x (some b))).card ≤ k := by
  have hsubD : assignDom (Function.update σ x (some b)) ⊆ insert x (assignDom σ) := by
    intro z hz
    rw [mem_assignDom] at hz
    by_cases hzx : z = x
    · exact hzx ▸ Finset.mem_insert_self _ _
    · simp only [Function.update_of_ne hzx] at hz
      exact Finset.mem_insert_of_mem (mem_assignDom.2 hz)
  calc (assignDom (Function.update σ x (some b))).card
      ≤ (insert x (assignDom σ)).card := Finset.card_le_card hsubD
    _ ≤ (assignDom σ).card + 1 := Finset.card_insert_le _ _
    _ ≤ k := by omega

/-- Restricting a `TwinWitness` to a sub-assignment `σ' ⊆ σ`. -/
private noncomputable def TwinWitness.restrict {k : ℕ} {G : ColoredGraph V} {H : ColoredGraph W}
    {σ σ' : PartialAssign (V × Bool) (W × Bool)} {pts : Finset ((V × Bool) × (W × Bool))}
    {r : ℕ} (W' : TwinWitness (k := k) G H σ pts r) (hsub : SubAssign σ' σ) :
    TwinWitness (k := k) G H σ' (pts ∩ assignDom σ') r := by
  classical
  let pts' := pts ∩ assignDom σ'
  let keep : Fin k → Prop := fun i ↦
    match W'.pos i with
    | none => False
    | some (u, v, _) => ∃ x, (σ' x).isSome ∧ x ∉ pts' ∧ twinOrigins x = (u, v)
  let pos' : BlockingPos k V W := fun i ↦ if keep i then W'.pos i else none
  have hsubPos : pos'.SubPos W'.pos := by
    rw [BlockingPos.subPos_iff]
    intro i x hi
    dsimp [pos'] at hi
    split_ifs at hi with hk
    · exact hi
  have hsubPos' := BlockingPos.subPos_iff.1 hsubPos
  have hσ_of_σ' : ∀ x, (σ' x).isSome → σ x = σ' x := by
    intro x hx
    cases h : σ' x with
    | none => simp [h] at hx
    | some b => exact hsub.apply h
  refine ⟨pos', W'.par, ?_, ?_, ?_, ?_, ?_, ?_, W'.dup_wins.of_subPos hsubPos⟩
  · intro x hx
    rw [Finset.mem_inter, mem_assignDom] at hx
    have hpt := W'.pts_point x hx.1
    refine ⟨?_, fun y hy horig ↦ hpt.2 y (by rw [hσ_of_σ' y hy]; exact hy) horig⟩
    rw [← hσ_of_σ' x hx.2]; exact hpt.1
  · intro i j u₁ v₁ m₁ u₂ v₂ m₂ hi hj heq
    exact W'.pos_inj i j u₁ v₁ m₁ u₂ v₂ m₂ (hsubPos' i _ hi) (hsubPos' j _ hj) heq
  · intro i u v m hi
    dsimp [pos'] at hi
    split_ifs at hi with hk
    · simp only [keep, hi] at hk
      exact hk
  · intro i u v hi x hx horig
    have h1 := W'.reg_par i u v (hsubPos' i _ hi) x (by rw [hσ_of_σ' x hx]; exact hx) horig
    rwa [hσ_of_σ' x hx] at h1
  · intro x hx
    obtain ⟨i, hi⟩ := W'.one_reg x (hsub.apply hx)
    have hxnotpts : x ∉ pts' := by
      intro hmem
      have h1 := (W'.pts_point x (Finset.mem_inter.1 hmem).1).1
      rw [hsub.apply hx] at h1; simp at h1
    have hki : keep i := by
      simp only [keep, hi]
      exact ⟨x, by simp [hx], hxnotpts, rfl⟩
    exact ⟨i, by simp [pos', hki, hi]⟩
  · intro x hx hxnotpts
    have hxnotpts0 : x ∉ pts := fun h ↦
      hxnotpts (Finset.mem_inter.2 ⟨h, mem_assignDom.2 (by simp [hx])⟩)
    obtain ⟨i, m, hi⟩ := W'.zero_peb x (hsub.apply hx) hxnotpts0
    have hki : keep i := by
      simp only [keep, hi]
      exact ⟨x, by simp [hx], hxnotpts, rfl⟩
    exact ⟨i, m, by simp [pos', hki, hi]⟩

omit [DecidableEq V] [DecidableEq W] in
/-- Base case: if `r ≥ 1`, a witnessed position `σ` cannot falsify any clause of
`ISO(X(G), X(H))`. -/
private theorem TwinWitness.not_falsifiedBy {k : ℕ} (hk : 1 ≤ k)
    {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign (V × Bool) (W × Bool)} {pts : Finset ((V × Bool) × (W × Bool))}
    {r : ℕ} (hr : 1 ≤ r) (W' : TwinWitness (k := k) G H σ pts r)
    (hdom_le : (assignDom σ).card ≤ k)
    {c : Clause ((V × Bool) × (W × Bool))} (hc : c ∈ isoCNF G.twinned H.twinned)
    (hf : Clause.FalsifiedBy σ c) : False := by
  classical
  have hiso := W'.dup_wins.partialIso
  rcases (mem_isoCNF_iff G.twinned H.twinned).1 hc with hcol | ⟨x, y, hinc, rfl⟩
  · -- `c` is a color clause of `X(G), X(H)`!
    -- Helper: every `z` with `(z, true) ∈ c` satisfies `σ z = some false`.
    -- Split on row color clause vs col color clause.
    rcases isColorClause_iff.1 hcol with ⟨⟨u, a⟩, rfl⟩ | ⟨⟨v, b⟩, rfl⟩
    · -- Row color clause for `(u, a)`!
      -- If `H.colorClass (G.color u)` is empty, pick any pebble `0 : Fin k` and play regular move
      -- `u` in `G`!
      by_cases hemp : (H.colorClass (G.color u)).Nonempty
      · -- There is `v₀ ∈ H.colorClass (G.color u)`, so BOTH `((u, a), (v₀, false))` and
        -- `((u, a), (v₀, true))` are in `assignDom σ \ pts` with the SAME `twinOrigins = (u, v₀)`!
        obtain ⟨v₀, hv₀⟩ := hemp
        have hv₀col : H.color v₀ = G.color u := (H.mem_colorClass).1 hv₀
        let x₀ : (V × Bool) × (W × Bool) := ((u, a), (v₀, false))
        let x₁ : (V × Bool) × (W × Bool) := ((u, a), (v₀, true))
        have hx₀_mem : (x₀, true) ∈ rowColorClause G.twinned H.twinned (u, a) :=
          (mem_rowColorClause G.twinned H.twinned (u, a)).2 ⟨(v₀, false), by simpa using hv₀col,
            rfl⟩
        have hx₁_mem : (x₁, true) ∈ rowColorClause G.twinned H.twinned (u, a) :=
          (mem_rowColorClause G.twinned H.twinned (u, a)).2 ⟨(v₀, true), by simpa using hv₀col, rfl⟩
        have hσx₀ : σ x₀ = some false := hf (x₀, true) hx₀_mem
        have hσx₁ : σ x₁ = some false := hf (x₁, true) hx₁_mem
        have hx₀₁ : x₀ ≠ x₁ := by intro h; simp [x₀, x₁] at h
        have hx₀_not : x₀ ∉ pts := fun h ↦
          hx₀₁ ((W'.pts_point x₀ h).2 x₁ (by simp [hσx₁]) rfl).symm
        have hx₁_not : x₁ ∉ pts := fun h ↦
          hx₀₁ ((W'.pts_point x₁ h).2 x₀ (by simp [hσx₀]) rfl)
        -- Hence `((assignDom σ \ pts).image twinOrigins).card < (assignDom σ \ pts).card ≤ k`!
        have hlt_img : ((assignDom σ \ pts).image twinOrigins).card < k := by
          have hmem₀ : x₀ ∈ assignDom σ \ pts :=
            Finset.mem_sdiff.2 ⟨mem_assignDom.2 (by simp [hσx₀]), hx₀_not⟩
          have hmem₁ : x₁ ∈ assignDom σ \ pts :=
            Finset.mem_sdiff.2 ⟨mem_assignDom.2 (by simp [hσx₁]), hx₁_not⟩
          have hsub : (assignDom σ \ pts).image twinOrigins =
              ((assignDom σ \ pts).erase x₁).image twinOrigins := by
            ext uv
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨z, hz, rfl⟩
              by_cases hz₁ : z = x₁
              · exact ⟨x₀, ⟨hx₀₁, hmem₀⟩, by rw [hz₁]; rfl⟩
              · exact ⟨z, ⟨hz₁, hz⟩, rfl⟩
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩
              exact ⟨z, hz, rfl⟩
          rw [hsub]
          have hcard_erase : ((assignDom σ \ pts).erase x₁).card < (assignDom σ \ pts).card :=
            Finset.card_erase_lt_of_mem hmem₁
          have hle_sdiff : (assignDom σ \ pts).card ≤ (assignDom σ).card :=
            Finset.card_le_card Finset.sdiff_subset
          exact lt_of_le_of_lt Finset.card_image_le
            (lt_of_lt_of_le hcard_erase (hle_sdiff.trans hdom_le))
        obtain ⟨p, hp⟩ := W'.exists_free_pebble hlt_img
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
        obtain ⟨v, hv⟩ := W'.dup_wins.regularLeft p u
        have hiso' := hv.partialIso
        have hvcol : H.color v = G.color u :=
          (hiso'.regularPart_iso.color_eq
            (BlockingPos.regularPart_eq_some
              (by rw [BlockingPos.place_apply, Function.update_self]))).symm
        let z₀ : (V × Bool) × (W × Bool) := ((u, a), (v, false))
        let z₁ : (V × Bool) × (W × Bool) := ((u, a), (v, true))
        have hσz₀ : σ z₀ = some false :=
          hf (z₀, true) ((mem_rowColorClause G.twinned H.twinned (u, a)).2
            ⟨(v, false), by simpa using hvcol, rfl⟩)
        have hσz₁ : σ z₁ = some false :=
          hf (z₁, true) ((mem_rowColorClause G.twinned H.twinned (u, a)).2
            ⟨(v, true), by simpa using hvcol, rfl⟩)
        have hz₀_not : z₀ ∉ pts := fun h ↦ by
          have := (W'.pts_point z₀ h).2 z₁ (by simp [hσz₁]) rfl
          simp [z₀, z₁] at this
        obtain ⟨i, m, hi⟩ := W'.zero_peb z₀ hσz₀ hz₀_not
        cases m with
        | regular =>
          -- Impossible: `z₀` and `z₁` have opposite `twinParity`, so one would have `σ = some
          -- true`!
          have h0 := W'.reg_par i u v hi z₀ (by simp [hσz₀]) rfl
          have h1 := W'.reg_par i u v hi z₁ (by simp [hσz₁]) rfl
          rw [hσz₀] at h0; rw [hσz₁] at h1
          simp only [Option.some.injEq, twinParity, z₀, z₁] at h0 h1
          cases a <;> cases hpar : W'.par u v <;>
            simp only [hpar, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
              decide_true] at h0 h1 <;>
            first | exact Bool.false_ne_true h0 | exact Bool.false_ne_true h1
        | blocking =>
          have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
          have hi' : (W'.pos.place p u v .regular) i = some (u, v, .blocking) := by
            rw [BlockingPos.place_apply, Function.update_of_ne hip, hi]
          exact hiso'.not_regular_and_blocking
            (by rw [BlockingPos.place_apply, Function.update_self]) hi'
      · -- `H.colorClass (G.color u)` is empty: Spoiler plays `0 : Fin k` on `u` in `G`!
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
        obtain ⟨v, hv⟩ := W'.dup_wins.regularLeft ⟨0, hk⟩ u
        have hvcol := hv.partialIso.regularPart_iso.color_eq
          (BlockingPos.regularPart_eq_some (by rw [BlockingPos.place_apply, Function.update_self]))
        exact hemp ⟨v, (H.mem_colorClass).2 hvcol.symm⟩
    · -- Symmetric: column color clause for `(v, b)`!
      by_cases hemp : (G.colorClass (H.color v)).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hemp
        have hu₀col : G.color u₀ = H.color v := (G.mem_colorClass).1 hu₀
        let x₀ : (V × Bool) × (W × Bool) := ((u₀, false), (v, b))
        let x₁ : (V × Bool) × (W × Bool) := ((u₀, true), (v, b))
        have hσx₀ : σ x₀ = some false :=
          hf (x₀, true) ((mem_colColorClause G.twinned H.twinned (v, b)).2
            ⟨(u₀, false), by simpa using hu₀col, rfl⟩)
        have hσx₁ : σ x₁ = some false :=
          hf (x₁, true) ((mem_colColorClause G.twinned H.twinned (v, b)).2
            ⟨(u₀, true), by simpa using hu₀col, rfl⟩)
        have hx₀₁ : x₀ ≠ x₁ := by intro h; simp [x₀, x₁] at h
        have hx₀_not : x₀ ∉ pts := fun h ↦
          hx₀₁ ((W'.pts_point x₀ h).2 x₁ (by simp [hσx₁]) rfl).symm
        have hx₁_not : x₁ ∉ pts := fun h ↦
          hx₀₁ ((W'.pts_point x₁ h).2 x₀ (by simp [hσx₀]) rfl)
        have hlt_img : ((assignDom σ \ pts).image twinOrigins).card < k := by
          have hmem₀ : x₀ ∈ assignDom σ \ pts :=
            Finset.mem_sdiff.2 ⟨mem_assignDom.2 (by simp [hσx₀]), hx₀_not⟩
          have hmem₁ : x₁ ∈ assignDom σ \ pts :=
            Finset.mem_sdiff.2 ⟨mem_assignDom.2 (by simp [hσx₁]), hx₁_not⟩
          have hsub : (assignDom σ \ pts).image twinOrigins =
              ((assignDom σ \ pts).erase x₁).image twinOrigins := by
            ext uv
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨z, hz, rfl⟩
              by_cases hz₁ : z = x₁
              · exact ⟨x₀, ⟨hx₀₁, hmem₀⟩, by rw [hz₁]; rfl⟩
              · exact ⟨z, ⟨hz₁, hz⟩, rfl⟩
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩
              exact ⟨z, hz, rfl⟩
          rw [hsub]
          have hcard_erase := Finset.card_erase_lt_of_mem hmem₁
          have hle_sdiff : (assignDom σ \ pts).card ≤ (assignDom σ).card :=
            Finset.card_le_card Finset.sdiff_subset
          exact lt_of_le_of_lt Finset.card_image_le
            (lt_of_lt_of_le hcard_erase (hle_sdiff.trans hdom_le))
        obtain ⟨p, hp⟩ := W'.exists_free_pebble hlt_img
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
        obtain ⟨u, hu⟩ := W'.dup_wins.regularRight p v
        have hiso' := hu.partialIso
        have hucol : G.color u = H.color v :=
          hiso'.regularPart_iso.color_eq
            (BlockingPos.regularPart_eq_some (i := p) (by simp [BlockingPos.place_apply]))
        let z₀ : (V × Bool) × (W × Bool) := ((u, false), (v, b))
        let z₁ : (V × Bool) × (W × Bool) := ((u, true), (v, b))
        have hσz₀ : σ z₀ = some false :=
          hf (z₀, true) ((mem_colColorClause G.twinned H.twinned (v, b)).2
            ⟨(u, false), by simpa using hucol, rfl⟩)
        have hσz₁ : σ z₁ = some false :=
          hf (z₁, true) ((mem_colColorClause G.twinned H.twinned (v, b)).2
            ⟨(u, true), by simpa using hucol, rfl⟩)
        have hz₀_not : z₀ ∉ pts := fun h ↦ by
          have := (W'.pts_point z₀ h).2 z₁ (by simp [hσz₁]) rfl
          simp [z₀, z₁] at this
        obtain ⟨i, m, hi⟩ := W'.zero_peb z₀ hσz₀ hz₀_not
        cases m with
        | regular =>
          have h0 := W'.reg_par i u v hi z₀ (by simp [hσz₀]) rfl
          have h1 := W'.reg_par i u v hi z₁ (by simp [hσz₁]) rfl
          rw [hσz₀] at h0; rw [hσz₁] at h1
          simp only [Option.some.injEq, twinParity, z₀, z₁] at h0 h1
          cases b <;> cases hpar : W'.par u v <;>
            simp only [hpar, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
              decide_true] at h0 h1 <;>
            first | exact Bool.false_ne_true h0 | exact Bool.false_ne_true h1
        | blocking =>
          have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
          have hi' : (W'.pos.place p u v .regular) i = some (u, v, .blocking) := by
            rw [BlockingPos.place_apply, Function.update_of_ne hip, hi]
          exact hiso'.not_regular_and_blocking
            (by rw [BlockingPos.place_apply, Function.update_self]) hi'
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
        obtain ⟨u, hu⟩ := W'.dup_wins.regularRight ⟨0, hk⟩ v
        have hucol := hu.partialIso.regularPart_iso.color_eq
          (BlockingPos.regularPart_eq_some (by rw [BlockingPos.place_apply, Function.update_self]))
        exact hemp ⟨u, (G.mem_colorClass).2 hucol⟩
  · -- Binary negative clause `[(x, false), (y, false)]`: `σ x = σ y = some true`!
    have hσx : σ x = some true := by simpa using hf (x, false) (by simp)
    have hσy : σ y = some true := by simpa using hf (y, false) (by simp)
    obtain ⟨i, hi⟩ := W'.one_reg x hσx
    obtain ⟨j, hj⟩ := W'.one_reg y hσy
    have hpair := hiso.regularPart_iso.pair_iff
      (BlockingPos.regularPart_eq_some hi) (BlockingPos.regularPart_eq_some hj)
    by_cases horig : x.1.1 = y.1.1
    · have horig2 : x.2.1 = y.2.1 := hpair.1.1 horig
      have hxpar := W'.reg_par i x.1.1 x.2.1 hi x (by simp [hσx]) rfl
      have hypar := W'.reg_par i x.1.1 x.2.1 hi y (by simp [hσy]) (Prod.ext horig.symm horig2.symm)
      rw [hσx] at hxpar; rw [hσy] at hypar
      simp only [Option.some.injEq, twinParity] at hxpar hypar
      have hxpar' : xor x.1.2 x.2.2 = W'.par x.1.1 x.2.1 := of_decide_eq_true hxpar.symm
      have hypar' : xor y.1.2 y.2.2 = W'.par x.1.1 x.2.1 := of_decide_eq_true hypar.symm
      have hpar_eq : xor x.1.2 x.2.2 = xor y.1.2 y.2.2 := hxpar'.trans hypar'.symm
      rcases pairIncompatible_iff.1 hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h12 : x.1.2 = y.1.2 := congrArg Prod.snd h1
        have h22 : x.2.2 = y.2.2 := by
          rw [h12] at hpar_eq
          cases ha : y.1.2 <;> cases hb : x.2.2 <;> cases hc : y.2.2 <;>
            simp only [ha, hb, hc, Bool.xor_false, Bool.xor_true] at hpar_eq <;>
            first | rfl | contradiction
        exact h2 (Prod.ext horig2 h22)
      · have h22 : x.2.2 = y.2.2 := congrArg Prod.snd h2
        have h12 : x.1.2 = y.1.2 := by
          rw [h22] at hpar_eq
          cases ha : x.1.2 <;> cases hb : y.1.2 <;> cases hc : y.2.2 <;>
            simp only [ha, hb, hc, Bool.xor_false, Bool.xor_true] at hpar_eq <;>
            first | rfl | contradiction
        exact h1 (Prod.ext horig h12)
      · have h12 : x.1.2 ≠ y.1.2 := fun h ↦ h1 (Prod.ext horig h)
        have h22 : x.2.2 ≠ y.2.2 := fun h ↦ by
          rw [h] at hpar_eq
          have : x.1.2 = y.1.2 := by
            cases ha : x.1.2 <;> cases hb : y.1.2 <;> cases hc : y.2.2 <;>
              simp only [ha, hb, hc, Bool.xor_false, Bool.xor_true] at hpar_eq <;>
              first | rfl | contradiction
          exact h12 this
        have hadjG : G.twinned.Adj x.1 y.1 :=
          (ColoredGraph.twinned_adj_iff G x.1 y.1).2 (Or.inr ⟨horig, h12⟩)
        have hadjH : H.twinned.Adj x.2 y.2 :=
          (ColoredGraph.twinned_adj_iff H x.2 y.2).2 (Or.inr ⟨horig2, h22⟩)
        exact (h2.1 hadjG) hadjH
    · have horig2 : x.2.1 ≠ y.2.1 := fun h ↦ horig (hpair.1.2 h)
      rcases pairIncompatible_iff.1 hinc with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact horig (congrArg Prod.fst h1)
      · exact horig2 (congrArg Prod.fst h2)
      · have hGadj : G.twinned.Adj x.1 y.1 ↔ G.Adj x.1.1 y.1.1 := by
          simp [ColoredGraph.twinned_adj_iff, horig]
        have hHadj : H.twinned.Adj x.2 y.2 ↔ H.Adj x.2.1 y.2.1 := by
          simp [ColoredGraph.twinned_adj_iff, horig2]
        rw [hGadj, hHadj] at h2
        exact absurd hpair.2 (by tauto)

/-- **Claim `claim: witness_implies_points`** (`arXiv:2407.17947`, Appendix B):
if `ProverWins G.twinned H.twinned k p σ` (with `|dom σ| ≤ k`) and `(σ, pts)` has a
`(t + pts.card)`-round witness, then `t ≤ p`. -/
private theorem witness_implies_points {k : ℕ} (hk : 1 ≤ k)
    {G : ColoredGraph V} {H : ColoredGraph W}
    {p : ℕ} {σ : PartialAssign (V × Bool) (W × Bool)}
    (hpw : ProverWins G.twinned H.twinned k p σ) :
    (assignDom σ).card ≤ k →
    ∀ {t : ℕ} {pts : Finset ((V × Bool) × (W × Bool))},
      TwinWitness (k := k) G H σ pts (t + pts.card) → t ≤ p := by
  induction hpw with
  | @win r σ c hc hf =>
    intro hdom t pts W'
    by_cases ht : t = 0
    · omega
    · exfalso
      exact W'.not_falsifiedBy hk (by omega) hdom hc hf
  | @resMove r σ σ' hsub hcard x hx _ bPt _ ihComm ihPt =>
    intro _ t pts W'
    classical
    by_cases ht : t = 0
    · omega
    · let pts' := pts ∩ assignDom σ'
      have hpts'_le : pts'.card ≤ pts.card := Finset.card_le_card Finset.inter_subset_left
      let W₁ : TwinWitness (k := k) G H σ' pts' (t + pts'.card) :=
        ⟨(W'.restrict hsub).pos, (W'.restrict hsub).par, (W'.restrict hsub).pts_point,
         (W'.restrict hsub).pos_inj, (W'.restrict hsub).pos_dom, (W'.restrict hsub).reg_par,
         (W'.restrict hsub).one_reg, (W'.restrict hsub).zero_peb,
         (W'.restrict hsub).dup_wins.mono (by omega)⟩
      have hlt_img : ((assignDom σ' \ pts').image twinOrigins).card < k := by
        calc ((assignDom σ' \ pts').image twinOrigins).card
            ≤ (assignDom σ' \ pts').card := Finset.card_image_le
          _ ≤ (assignDom σ').card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ k - 1 := hcard
          _ < k := by omega
      set u := x.1.1
      set v := x.2.1
      by_cases hpeb : ∃ i m, W₁.pos i = some (u, v, m)
      · obtain ⟨i₀, m₀, hi₀⟩ := hpeb
        cases m₀ with
        | regular =>
          let b := decide (twinParity x = W₁.par u v)
          let σ'' := Function.update σ' x (some b)
          have hW'' : TwinWitness (k := k) G H σ'' pts' (t + pts'.card) := by
            refine ⟨W₁.pos, W₁.par, ?_, W₁.pos_inj, ?_, ?_, ?_, ?_, W₁.dup_wins⟩
            · intro y hy
              have hpt := W₁.pts_point y hy
              have hyx : y ≠ x := fun heq ↦ by have h1 := hpt.1; rw [heq, hx] at h1; simp at h1
              refine ⟨by simp [σ'', Function.update_of_ne hyx, hpt.1], fun z hz horig ↦ ?_⟩
              by_cases hzx : z = x
              · subst hzx
                obtain ⟨w, hwdom, hwpts, hworig⟩ := W₁.pos_dom i₀ u v .regular hi₀
                exact absurd ((hpt.2 w hwdom (hworig.trans horig)) ▸ hy) hwpts
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact hpt.2 z hz horig
            · intro i u' v' m hi
              obtain ⟨z, hzdom, hzpts, hzorig⟩ := W₁.pos_dom i u' v' m hi
              have hzx : z ≠ x := fun heq ↦ by rw [heq, hx] at hzdom; simp at hzdom
              exact ⟨z, by simp [σ'', Function.update_of_ne hzx, hzdom], hzpts, hzorig⟩
            · intro i u' v' hi z hz horig
              by_cases hzx : z = x
              · subst hzx
                have hi_eq : i = i₀ := W₁.pos_inj i i₀ u' v' .regular u v .regular hi hi₀
                  (Prod.ext (congrArg Prod.fst horig.symm) (congrArg Prod.snd horig.symm))
                subst hi_eq
                have hEq : (u', v') = (u, v) := by
                  rw [hi₀] at hi
                  simp only [Option.some.injEq, Prod.mk.injEq] at hi
                  exact Prod.ext hi.1.symm hi.2.1.symm
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
                simp [σ'', b]
              · simp only [σ'', Function.update_of_ne hzx] at hz ⊢
                exact W₁.reg_par i u' v' hi z hz horig
            · intro z hz
              by_cases hzx : z = x
              · subst hzx; exact ⟨i₀, hi₀⟩
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact W₁.one_reg z hz
            · intro z hz hznot
              by_cases hzx : z = x
              · subst hzx; exact ⟨i₀, .regular, hi₀⟩
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact W₁.zero_peb z hz hznot
          exact ihComm b (card_assignDom_update_le hk hcard x b) hW''
        | blocking =>
          let σ'' := Function.update σ' x (some false)
          have hW'' : TwinWitness (k := k) G H σ'' pts' (t + pts'.card) := by
            refine ⟨W₁.pos, W₁.par, ?_, W₁.pos_inj, ?_, ?_, ?_, ?_, W₁.dup_wins⟩
            · intro y hy
              have hpt := W₁.pts_point y hy
              have hyx : y ≠ x := fun heq ↦ by have h1 := hpt.1; rw [heq, hx] at h1; simp at h1
              refine ⟨by simp [σ'', Function.update_of_ne hyx, hpt.1], fun z hz horig ↦ ?_⟩
              by_cases hzx : z = x
              · subst hzx
                obtain ⟨w, hwdom, hwpts, hworig⟩ := W₁.pos_dom i₀ u v .blocking hi₀
                exact absurd ((hpt.2 w hwdom (hworig.trans horig)) ▸ hy) hwpts
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact hpt.2 z hz horig
            · intro i u' v' m hi
              obtain ⟨z, hzdom, hzpts, hzorig⟩ := W₁.pos_dom i u' v' m hi
              have hzx : z ≠ x := fun heq ↦ by rw [heq, hx] at hzdom; simp at hzdom
              exact ⟨z, by simp [σ'', Function.update_of_ne hzx, hzdom], hzpts, hzorig⟩
            · intro i u' v' hi z hz horig
              by_cases hzx : z = x
              · subst hzx
                have hi_eq : i = i₀ := W₁.pos_inj i i₀ u' v' .regular u v .blocking hi hi₀
                  (Prod.ext (congrArg Prod.fst horig.symm) (congrArg Prod.snd horig.symm))
                subst hi_eq; rw [hi₀] at hi; simp at hi
              · simp only [σ'', Function.update_of_ne hzx] at hz ⊢
                exact W₁.reg_par i u' v' hi z hz horig
            · intro z hz
              by_cases hzx : z = x
              · subst hzx; simp [σ''] at hz
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact W₁.one_reg z hz
            · intro z hz hznot
              by_cases hzx : z = x
              · subst hzx; exact ⟨i₀, .blocking, hi₀⟩
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact W₁.zero_peb z hz hznot
          exact ihComm false (card_assignDom_update_le hk hcard x false) hW''
      · obtain ⟨p, hp⟩ := W₁.exists_free_pebble hlt_img
        have hpos_step : t + pts'.card = (t + pts'.card - 1) + 1 := by omega
        have hdup_succ : DuplicatorBlockingWins G H ((t + pts'.card - 1) + 1) W₁.pos :=
          hpos_step ▸ W₁.dup_wins
        rcases hdup_succ.blocking p u v with hreg | hblk
        · by_cases hy_ex : ∃ y ∈ pts', twinOrigins y = (u, v)
          · obtain ⟨y, hy_mem, hy_orig⟩ := hy_ex
            have hpty := W₁.pts_point y hy_mem
            have hyx : y ≠ x := fun heq ↦ by have h1 := hpty.1; rw [heq, hx] at h1; simp at h1
            let newPar : V → W → Bool := fun u' v' ↦
              if u' = u ∧ v' = v then !twinParity y else W₁.par u' v'
            let b := decide (twinParity x = !twinParity y)
            let σ'' := Function.update σ' x (some b)
            let pts'' := pts'.erase y
            have hpts''_card : t + pts''.card = t + pts'.card - 1 := by
              have hce := Finset.card_erase_of_mem hy_mem
              have hpos_card : 1 ≤ pts'.card := Finset.card_pos.2 ⟨y, hy_mem⟩
              dsimp only [pts'']; omega
            have hW'' : TwinWitness (k := k) G H σ'' pts'' (t + pts''.card) := by
              refine ⟨W₁.pos.place p u v .regular, newPar, ?_, W₁.pos_inj_place hpeb, ?_, ?_, ?_,
                ?_, hpts''_card.symm ▸ hreg⟩
              · intro z hz
                rw [Finset.mem_erase] at hz
                have hptz := W₁.pts_point z hz.2
                have hzx : z ≠ x := fun heq ↦ by have h1 := hptz.1; rw [heq, hx] at h1; simp at h1
                refine ⟨by simp [σ'', Function.update_of_ne hzx, hptz.1], fun w hw horig ↦ ?_⟩
                by_cases hwx : w = x
                · subst hwx
                  exact absurd (hptz.2 y (by simp [hpty.1]) (hy_orig.trans horig)).symm hz.1
                · simp only [σ'', Function.update_of_ne hwx] at hw
                  exact hptz.2 w hw horig
              · intro i u' v' m hi
                by_cases hip : i = p
                · subst hip
                  simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                    Prod.mk.injEq] at hi
                  obtain ⟨rfl, rfl, _⟩ := hi
                  exact ⟨x, by simp [σ''],
                    fun h ↦ hyx ((W₁.pts_point x (Finset.mem_of_mem_erase h)).1
                    |> fun h0 ↦ by rw [hx] at h0; simp at h0), rfl⟩
                · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                  obtain ⟨z, hzdom, hzpts, hzorig⟩ := W₁.pos_dom i u' v' m hi
                  have hzx : z ≠ x := fun heq ↦ by rw [heq, hx] at hzdom; simp at hzdom
                  exact ⟨z, by simp [σ'', Function.update_of_ne hzx, hzdom],
                    fun h ↦ hzpts (Finset.mem_of_mem_erase h), hzorig⟩
              · intro i u' v' hi z hz horig
                by_cases hip : i = p
                · subst hip
                  simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                    Prod.mk.injEq] at hi
                  obtain ⟨rfl, rfl, _⟩ := hi
                  by_cases hzx : z = x
                  · subst hzx; simp [σ'', b, newPar]
                  · simp only [σ'', Function.update_of_ne hzx] at hz ⊢
                    have hzy : z = y := hpty.2 z hz (horig.trans hy_orig.symm)
                    subst hzy; simp [newPar, hpty.1]
                · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                  have hne_uv : ¬ (u' = u ∧ v' = v) := fun ⟨h1, h2⟩ ↦
                    hpeb ⟨i, .regular, h1 ▸ h2 ▸ hi⟩
                  have hzx : z ≠ x := fun heq ↦
                    hne_uv (Prod.mk.inj (by simpa [heq, twinOrigins, u, v] using horig.symm))
                  simp only [σ'', Function.update_of_ne hzx, newPar, hne_uv, ite_false] at hz ⊢
                  exact W₁.reg_par i u' v' hi z hz horig
              · intro z hz
                by_cases hzx : z = x
                · subst hzx; exact ⟨p, by simp [BlockingPos.place_apply, u, v]⟩
                · simp only [σ'', Function.update_of_ne hzx] at hz
                  obtain ⟨i, hi⟩ := W₁.one_reg z hz
                  have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                  exact ⟨i, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
              · intro z hz hznot
                by_cases hzx : z = x
                · subst hzx; exact ⟨p, .regular, by simp [BlockingPos.place_apply, u, v]⟩
                · simp only [σ'', Function.update_of_ne hzx] at hz
                  by_cases hzy : z = y
                  · subst hzy
                    obtain ⟨h1, h2⟩ := Prod.mk.inj hy_orig
                    exact ⟨p, .regular, by simp [BlockingPos.place_apply, h1, h2]⟩
                  · have hznot' : z ∉ pts' := fun h ↦ hznot (Finset.mem_erase.2 ⟨hzy, h⟩)
                    obtain ⟨i, m, hi⟩ := W₁.zero_peb z hz hznot'
                    have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                    exact ⟨i, m, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
            exact ihComm b (card_assignDom_update_le hk hcard x b) hW''
          · have hno_orig : ∀ z, (σ' z).isSome → twinOrigins z ≠ (u, v) := by
              intro z hz horig
              cases hσz : σ' z with
              | none => simp [hσz] at hz
              | some b =>
                cases b with
                | true =>
                  obtain ⟨i, hi⟩ := W₁.one_reg z hσz
                  obtain ⟨h1, h2⟩ := Prod.mk.inj horig
                  exact hpeb ⟨i, .regular, by simpa [h1, h2] using hi⟩
                | false =>
                  by_cases hzpts : z ∈ pts'
                  · exact hy_ex ⟨z, hzpts, horig⟩
                  · obtain ⟨i, m, hi⟩ := W₁.zero_peb z hσz hzpts
                    obtain ⟨h1, h2⟩ := Prod.mk.inj horig
                    exact hpeb ⟨i, m, by simpa [h1, h2] using hi⟩
            cases bPt with
            | true =>
              let σ'' := Function.update σ' x (some true)
              let newPar : V → W → Bool := fun u' v' ↦
                if u' = u ∧ v' = v then twinParity x else W₁.par u' v'
              have hstep : (t - 1) + pts'.card = t + pts'.card - 1 := by omega
              have hW'' : TwinWitness (k := k) G H σ'' pts' ((t - 1) + pts'.card) := by
                refine ⟨W₁.pos.place p u v .regular, newPar, ?_, W₁.pos_inj_place hpeb, ?_, ?_, ?_,
                  ?_, hstep.symm ▸ hreg⟩
                · intro y hy
                  have hpt := W₁.pts_point y hy
                  have hyx : y ≠ x := fun heq ↦ by have h1 := hpt.1; rw [heq, hx] at h1; simp at h1
                  refine ⟨by simp [σ'', Function.update_of_ne hyx, hpt.1], fun z hz horig ↦ ?_⟩
                  by_cases hzx : z = x
                  · subst hzx; exact absurd horig.symm (hno_orig y (by simp [hpt.1]))
                  · simp only [σ'', Function.update_of_ne hzx] at hz
                    exact hpt.2 z hz horig
                · intro i u' v' m hi
                  by_cases hip : i = p
                  · subst hip
                    simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨rfl, rfl, _⟩ := hi
                    exact ⟨x, by simp [σ''],
                      fun h ↦ by have := (W₁.pts_point x h).1; rw [hx] at this; simp at this, rfl⟩
                  · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                    obtain ⟨z, hzdom, hzpts, hzorig⟩ := W₁.pos_dom i u' v' m hi
                    have hzx : z ≠ x := fun heq ↦ by rw [heq, hx] at hzdom; simp at hzdom
                    exact ⟨z, by simp [σ'', Function.update_of_ne hzx, hzdom], hzpts, hzorig⟩
                · intro i u' v' hi z hz horig
                  by_cases hip : i = p
                  · subst hip
                    simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨rfl, rfl, _⟩ := hi
                    by_cases hzx : z = x
                    · subst hzx; simp [σ'', newPar]
                    · simp only [σ'', Function.update_of_ne hzx] at hz
                      exact absurd horig (hno_orig z hz)
                  · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                    have hne_uv : ¬ (u' = u ∧ v' = v) := fun ⟨h1, h2⟩ ↦
                      hpeb ⟨i, .regular, h1 ▸ h2 ▸ hi⟩
                    have hzx : z ≠ x := fun heq ↦
                      hne_uv (Prod.mk.inj (by simpa [heq, twinOrigins, u, v] using horig.symm))
                    simp only [σ'', Function.update_of_ne hzx, newPar, hne_uv, ite_false] at hz ⊢
                    exact W₁.reg_par i u' v' hi z hz horig
                · intro z hz
                  by_cases hzx : z = x
                  · subst hzx; exact ⟨p, by simp [BlockingPos.place_apply, u, v]⟩
                  · simp only [σ'', Function.update_of_ne hzx] at hz
                    obtain ⟨i, hi⟩ := W₁.one_reg z hz
                    have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                    exact ⟨i, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
                · intro z hz hznot
                  by_cases hzx : z = x
                  · subst hzx; simp [σ''] at hz
                  · simp only [σ'', Function.update_of_ne hzx] at hz
                    obtain ⟨i, m, hi⟩ := W₁.zero_peb z hz hznot
                    have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                    exact ⟨i, m, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
              have hle := ihPt (card_assignDom_update_le hk hcard x true) hW''
              omega
            | false =>
              let σ'' := Function.update σ' x (some false)
              let pts'' := insert x pts'
              have hxnotpts' : x ∉ pts' := fun h ↦ by
                have := (W₁.pts_point x h).1; rw [hx] at this; simp at this
              have hstep : (t - 1) + pts''.card = t + pts'.card := by
                rw [Finset.card_insert_of_notMem hxnotpts']; omega
              have hW'' : TwinWitness (k := k) G H σ'' pts'' ((t - 1) + pts''.card) := by
                refine ⟨W₁.pos, W₁.par, ?_, W₁.pos_inj, ?_, ?_, ?_, ?_,
                  hstep.symm ▸ W₁.dup_wins⟩
                · intro y hy
                  rcases Finset.mem_insert.1 hy with rfl | hy'
                  · refine ⟨by simp [σ''], fun z hz horig ↦ ?_⟩
                    by_cases hzy : z = y
                    · exact hzy
                    · simp only [σ'', Function.update_of_ne hzy] at hz
                      exact absurd horig (hno_orig z hz)
                  · have hpt := W₁.pts_point y hy'
                    have hyx : y ≠ x := fun heq ↦ by
                      have h1 := hpt.1
                      rw [heq, hx] at h1
                      simp at h1
                    refine ⟨by simp [σ'', Function.update_of_ne hyx, hpt.1],
                      fun z hz horig ↦ ?_⟩
                    by_cases hzx : z = x
                    · subst hzx; exact absurd horig.symm (hno_orig y (by simp [hpt.1]))
                    · simp only [σ'', Function.update_of_ne hzx] at hz
                      exact hpt.2 z hz horig
                · intro i u' v' m hi
                  obtain ⟨z, hzdom, hzpts, hzorig⟩ := W₁.pos_dom i u' v' m hi
                  have hzx : z ≠ x := fun heq ↦ by rw [heq, hx] at hzdom; simp at hzdom
                  exact ⟨z, by simp [σ'', Function.update_of_ne hzx, hzdom],
                    fun h ↦ (Finset.mem_insert.1 h).elim hzx hzpts, hzorig⟩
                · intro i u' v' hi z hz horig
                  have hzx : z ≠ x := fun heq ↦ by
                    have h' : (u', v') = (u, v) := by
                      simpa [heq, twinOrigins, u, v] using horig.symm
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
                    exact hpeb ⟨i, .regular, hi⟩
                  simp only [σ'', Function.update_of_ne hzx] at hz ⊢
                  exact W₁.reg_par i u' v' hi z hz horig
                · intro z hz
                  by_cases hzx : z = x
                  · subst hzx; simp [σ''] at hz
                  · simp only [σ'', Function.update_of_ne hzx] at hz
                    exact W₁.one_reg z hz
                · intro z hz hznot
                  have hzx : z ≠ x := fun heq ↦ hznot (heq ▸ Finset.mem_insert_self _ _)
                  simp only [σ'', Function.update_of_ne hzx] at hz
                  exact W₁.zero_peb z hz (fun h ↦ hznot (Finset.mem_insert_of_mem h))
              have hle := ihPt (card_assignDom_update_le hk hcard x false) hW''
              omega
        · let σ'' := Function.update σ' x (some false)
          let pts'' := pts'.filter fun y ↦ twinOrigins y ≠ (u, v)
          have hpts''_le : pts''.card ≤ pts'.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hW'' : TwinWitness (k := k) G H σ'' pts'' (t + pts''.card) := by
            refine ⟨W₁.pos.place p u v .blocking, W₁.par, ?_, W₁.pos_inj_place hpeb, ?_, ?_, ?_, ?_,
              hblk.mono (by omega)⟩
            · intro y hy
              rw [Finset.mem_filter] at hy
              have hpt := W₁.pts_point y hy.1
              have hyx : y ≠ x := fun heq ↦ by have h1 := hpt.1; rw [heq, hx] at h1; simp at h1
              refine ⟨by simp [σ'', Function.update_of_ne hyx, hpt.1], fun z hz horig ↦ ?_⟩
              by_cases hzx : z = x
              · subst hzx; exact absurd horig.symm hy.2
              · simp only [σ'', Function.update_of_ne hzx] at hz
                exact hpt.2 z hz horig
            · intro i u' v' m hi
              by_cases hip : i = p
              · subst hip
                simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                  Prod.mk.injEq] at hi
                obtain ⟨rfl, rfl, _⟩ := hi
                exact ⟨x, by simp [σ''], fun h ↦ (Finset.mem_filter.1 h).2 rfl, rfl⟩
              · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                obtain ⟨z, hzdom, hzpts, hzorig⟩ := W₁.pos_dom i u' v' m hi
                have hzx : z ≠ x := fun heq ↦ by rw [heq, hx] at hzdom; simp at hzdom
                exact ⟨z, by simp [σ'', Function.update_of_ne hzx, hzdom],
                  fun h ↦ hzpts (Finset.mem_filter.1 h).1, hzorig⟩
            · intro i u' v' hi z hz horig
              by_cases hip : i = p
              · subst hip; simp [BlockingPos.place_apply] at hi
              · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                have hzx : z ≠ x := fun heq ↦ by
                  have h' : (u', v') = (u, v) := by
                    simpa [heq, twinOrigins, u, v] using horig.symm
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
                  exact hpeb ⟨i, .regular, hi⟩
                simp only [σ'', Function.update_of_ne hzx] at hz ⊢
                exact W₁.reg_par i u' v' hi z hz horig
            · intro z hz
              by_cases hzx : z = x
              · subst hzx; simp [σ''] at hz
              · simp only [σ'', Function.update_of_ne hzx] at hz
                obtain ⟨i, hi⟩ := W₁.one_reg z hz
                have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                exact ⟨i, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
            · intro z hz hznot
              by_cases hzx : z = x
              · subst hzx; exact ⟨p, .blocking, by simp [BlockingPos.place_apply, u, v]⟩
              · simp only [σ'', Function.update_of_ne hzx] at hz
                by_cases hzo : twinOrigins z = (u, v)
                · obtain ⟨h1, h2⟩ := Prod.mk.inj hzo
                  exact ⟨p, .blocking, by simp [BlockingPos.place_apply, h1, h2]⟩
                · have hznot' : z ∉ pts' := fun h ↦ hznot (Finset.mem_filter.2 ⟨h, hzo⟩)
                  obtain ⟨i, m, hi⟩ := W₁.zero_peb z hz hznot'
                  have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                  exact ⟨i, m, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
          exact ihComm false (card_assignDom_update_le hk hcard x false) hW''
  | @narrowMove r σ σ' hsub hcard C hC _ choice hpt_pos _ ihComm ihPt =>
    intro _ t pts W'
    classical
    by_cases ht : t = 0
    · omega
    · let pts' := pts ∩ assignDom σ'
      have hpts'_le : pts'.card ≤ pts.card := Finset.card_le_card Finset.inter_subset_left
      let W₁ : TwinWitness (k := k) G H σ' pts' (t + pts'.card) :=
        ⟨(W'.restrict hsub).pos, (W'.restrict hsub).par, (W'.restrict hsub).pts_point,
         (W'.restrict hsub).pos_inj, (W'.restrict hsub).pos_dom, (W'.restrict hsub).reg_par,
         (W'.restrict hsub).one_reg, (W'.restrict hsub).zero_peb,
         (W'.restrict hsub).dup_wins.mono (by omega)⟩
      have hlt_img : ((assignDom σ' \ pts').image twinOrigins).card < k := by
        calc ((assignDom σ' \ pts').image twinOrigins).card
            ≤ (assignDom σ' \ pts').card := Finset.card_image_le
          _ ≤ (assignDom σ').card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ k - 1 := hcard
          _ < k := by omega
      obtain ⟨p, hp⟩ := W₁.exists_free_pebble hlt_img
      have hpos_step : t + pts'.card = (t + pts'.card - 1) + 1 := by omega
      have hdup_succ : DuplicatorBlockingWins G H ((t + pts'.card - 1) + 1) W₁.pos :=
        hpos_step ▸ W₁.dup_wins
      have hhandle : ∀ (u : V) (v : W) (x₀ x₁ : (V × Bool) × (W × Bool)),
          (x₀, true) ∈ C → (x₁, true) ∈ C →
          twinOrigins x₀ = (u, v) → twinOrigins x₁ = (u, v) →
          twinParity x₀ = !twinParity x₁ →
          DuplicatorBlockingWins G H (t + pts'.card - 1) (W₁.pos.place p u v .regular) →
          t ≤ r := by
        intro u v x₀ x₁ hx₀C hx₁C ho₀ ho₁ hpar_opp hdup_next
        have hx₀₁ : x₀ ≠ x₁ :=
          fun h ↦ by rw [h] at hpar_opp; cases twinParity x₁ <;> simp at hpar_opp
        have hno_blk : ∀ i, W₁.pos i ≠ some (u, v, .blocking) := by
          intro i hi
          have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
          exact hdup_next.partialIso.not_regular_and_blocking
            (by rw [BlockingPos.place_apply, Function.update_self])
            (by rw [BlockingPos.place_apply, Function.update_of_ne hip, hi])
        by_cases hreg_ex : ∃ i, W₁.pos i = some (u, v, .regular)
        · obtain ⟨i₀, hi₀⟩ := hreg_ex
          have hz_ex : ∃ z, (z, true) ∈ C ∧ twinOrigins z = (u, v) ∧
            twinParity z = W₁.par u v := by
            by_cases h0 : twinParity x₀ = W₁.par u v
            · exact ⟨x₀, hx₀C, ho₀, h0⟩
            · refine ⟨x₁, hx₁C, ho₁, ?_⟩
              cases h0' : twinParity x₀ <;> cases h1' : twinParity x₁ <;>
                cases hp' : W₁.par u v <;>
                simp only [h0', h1', hp', Bool.not_true, Bool.not_false,
                  Bool.true_eq_false, Bool.false_eq_true] at h0 hpar_opp ⊢ <;>
                contradiction
          obtain ⟨z, hzC, hzorig, hzpar⟩ := hz_ex
          have hnz : σ' z ≠ some false := by
            intro h0
            have h1 := W₁.reg_par i₀ u v hi₀ z (by simp [h0]) hzorig
            rw [h0, hzpar] at h1; simp at h1
          let σ'' := Function.update σ' z (some true)
          have hW'' : TwinWitness (k := k) G H σ'' pts' (t + pts'.card) := by
            refine ⟨W₁.pos, W₁.par, ?_, W₁.pos_inj, ?_, ?_, ?_, ?_, W₁.dup_wins⟩
            · intro y hy
              have hpt := W₁.pts_point y hy
              have hyz : y ≠ z := fun heq ↦ hnz (heq ▸ hpt.1)
              refine ⟨by simp [σ'', Function.update_of_ne hyz, hpt.1], fun w hw horig ↦ ?_⟩
              by_cases hwz : w = z
              · subst hwz
                obtain ⟨q, hqdom, hqpts, hqorig⟩ := W₁.pos_dom i₀ u v .regular hi₀
                have hqy := hpt.2 q hqdom (hqorig.trans (hzorig.symm.trans horig))
                exact absurd (hqy ▸ hy) hqpts
              · simp only [σ'', Function.update_of_ne hwz] at hw
                exact hpt.2 w hw horig
            · intro i u' v' m hi
              obtain ⟨w, hwdom, hwpts, hworig⟩ := W₁.pos_dom i u' v' m hi
              by_cases hwz : w = z
              · subst hwz; exact ⟨w, by simp [σ''], hwpts, hworig⟩
              · exact ⟨w, by simp [σ'', Function.update_of_ne hwz, hwdom], hwpts, hworig⟩
            · intro i u' v' hi w hw horig
              by_cases hwz : w = z
              · subst hwz
                have hi_eq : i = i₀ := W₁.pos_inj i i₀ u' v' .regular u v .regular hi hi₀
                  (horig.symm.trans hzorig)
                subst hi_eq
                have hEq : (u', v') = (u, v) := by
                  rw [hi₀] at hi
                  simp only [Option.some.injEq, Prod.mk.injEq] at hi
                  exact Prod.ext hi.1.symm hi.2.1.symm
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
                simp [σ'', hzpar]
              · simp only [σ'', Function.update_of_ne hwz] at hw ⊢
                exact W₁.reg_par i u' v' hi w hw horig
            · intro w hw
              by_cases hwz : w = z
              · subst hwz
                obtain ⟨h1, h2⟩ := Prod.mk.inj hzorig
                exact ⟨i₀, by simpa [h1, h2] using hi₀⟩
              · simp only [σ'', Function.update_of_ne hwz] at hw
                exact W₁.one_reg w hw
            · intro w hw hwnot
              by_cases hwz : w = z
              · subst hwz; simp [σ''] at hw
              · simp only [σ'', Function.update_of_ne hwz] at hw
                exact W₁.zero_peb w hw hwnot
          exact ihComm z hzC hnz (card_assignDom_update_le hk hcard z true) hW''
        · have hno_peb : ¬ ∃ i m, W₁.pos i = some (u, v, m) := by
            rintro ⟨i, m, hi⟩
            cases m with
            | regular => exact hreg_ex ⟨i, hi⟩
            | blocking => exact hno_blk i hi
          by_cases hy_ex : ∃ y ∈ pts', twinOrigins y = (u, v)
          · obtain ⟨y, hy_mem, hy_orig⟩ := hy_ex
            have hpty := W₁.pts_point y hy_mem
            have hz_ex : ∃ z, (z, true) ∈ C ∧ twinOrigins z = (u, v) ∧
              twinParity z = !twinParity y := by
              by_cases h0 : twinParity x₀ = !twinParity y
              · exact ⟨x₀, hx₀C, ho₀, h0⟩
              · refine ⟨x₁, hx₁C, ho₁, ?_⟩
                cases h0' : twinParity x₀ <;> cases h1' : twinParity x₁ <;>
                  cases hy' : twinParity y <;>
                  simp only [h0', h1', hy', Bool.not_true, Bool.not_false,
                    Bool.true_eq_false, Bool.false_eq_true] at h0 hpar_opp ⊢ <;>
                  contradiction
            obtain ⟨z, hzC, hzorig, hzpar⟩ := hz_ex
            have hzy : z ≠ y := fun h ↦ by rw [h] at hzpar; cases twinParity y <;> simp at hzpar
            have hznone : σ' z = none := by
              cases hσz : σ' z with
              | none => rfl
              | some b =>
                exact absurd (hpty.2 z (by simp [hσz]) (hzorig.trans hy_orig.symm)) hzy
            have hnz : σ' z ≠ some false := by rw [hznone]; simp
            let newPar : V → W → Bool := fun u' v' ↦
              if u' = u ∧ v' = v then !twinParity y else W₁.par u' v'
            let σ'' := Function.update σ' z (some true)
            let pts'' := pts'.erase y
            have hpts''_card : t + pts''.card = t + pts'.card - 1 := by
              have hce := Finset.card_erase_of_mem hy_mem
              have hpos_card : 1 ≤ pts'.card := Finset.card_pos.2 ⟨y, hy_mem⟩
              dsimp only [pts'']; omega
            have hW'' : TwinWitness (k := k) G H σ'' pts'' (t + pts''.card) := by
              refine ⟨W₁.pos.place p u v .regular, newPar, ?_, W₁.pos_inj_place hno_peb, ?_, ?_,
                ?_, ?_, hpts''_card.symm ▸ hdup_next⟩
              · intro w hw
                rw [Finset.mem_erase] at hw
                have hptw := W₁.pts_point w hw.2
                have hwz : w ≠ z := fun heq ↦ by
                  have h1 := hptw.1
                  rw [heq, hznone] at h1
                  simp at h1
                refine ⟨by simp [σ'', Function.update_of_ne hwz, hptw.1], fun q hq horig ↦ ?_⟩
                by_cases hqz : q = z
                · subst hqz
                  have hyw := hptw.2 y (by simp [hpty.1]) (hy_orig.trans (hzorig.symm.trans horig))
                  exact absurd hyw.symm hw.1
                · simp only [σ'', Function.update_of_ne hqz] at hq
                  exact hptw.2 q hq horig
              · intro i u' v' m hi
                by_cases hip : i = p
                · subst hip
                  simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                    Prod.mk.injEq] at hi
                  obtain ⟨rfl, rfl, _⟩ := hi
                  exact ⟨z, by simp [σ''], fun h ↦ by
                    have := (W₁.pts_point z (Finset.mem_of_mem_erase h)).1
                    rw [hznone] at this; simp at this, hzorig⟩
                · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                  obtain ⟨w, hwdom, hwpts, hworig⟩ := W₁.pos_dom i u' v' m hi
                  have hwz : w ≠ z := fun heq ↦ by rw [heq, hznone] at hwdom; simp at hwdom
                  exact ⟨w, by simp [σ'', Function.update_of_ne hwz, hwdom],
                    fun h ↦ hwpts (Finset.mem_of_mem_erase h), hworig⟩
              · intro i u' v' hi w hw horig
                by_cases hip : i = p
                · subst hip
                  simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                    Prod.mk.injEq] at hi
                  obtain ⟨rfl, rfl, _⟩ := hi
                  by_cases hwz : w = z
                  · subst hwz; simp [σ'', newPar, hzpar]
                  · simp only [σ'', Function.update_of_ne hwz] at hw ⊢
                    have hwy := hpty.2 w hw (horig.trans hy_orig.symm)
                    subst hwy; simp [newPar, hpty.1]
                · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                  have hne_uv : ¬ (u' = u ∧ v' = v) := fun ⟨h1, h2⟩ ↦
                    hno_peb ⟨i, .regular, h1 ▸ h2 ▸ hi⟩
                  have hwz : w ≠ z := fun heq ↦
                    hne_uv (Prod.mk.inj (by rw [heq] at horig; exact horig.symm.trans hzorig))
                  simp only [σ'', Function.update_of_ne hwz, newPar, hne_uv, ite_false] at hw ⊢
                  exact W₁.reg_par i u' v' hi w hw horig
              · intro w hw
                by_cases hwz : w = z
                · subst hwz
                  obtain ⟨h1, h2⟩ := Prod.mk.inj hzorig
                  exact ⟨p, by simp [BlockingPos.place_apply, h1, h2]⟩
                · simp only [σ'', Function.update_of_ne hwz] at hw
                  obtain ⟨i, hi⟩ := W₁.one_reg w hw
                  have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                  exact ⟨i, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
              · intro w hw hwnot
                by_cases hwz : w = z
                · subst hwz; simp [σ''] at hw
                · simp only [σ'', Function.update_of_ne hwz] at hw
                  by_cases hwy : w = y
                  · subst hwy
                    obtain ⟨h1, h2⟩ := Prod.mk.inj hy_orig
                    exact ⟨p, .regular, by simp [BlockingPos.place_apply, h1, h2]⟩
                  · have hwnot' : w ∉ pts' := fun h ↦ hwnot (Finset.mem_erase.2 ⟨hwy, h⟩)
                    obtain ⟨i, m, hi⟩ := W₁.zero_peb w hw hwnot'
                    have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                    exact ⟨i, m, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
            exact ihComm z hzC hnz (card_assignDom_update_le hk hcard z true) hW''
          · have hno_orig : ∀ w, (σ' w).isSome → twinOrigins w ≠ (u, v) := by
              intro w hw horig
              cases hσw : σ' w with
              | none => simp [hσw] at hw
              | some b =>
                cases b with
                | true =>
                  obtain ⟨i, hi⟩ := W₁.one_reg w hσw
                  obtain ⟨h1, h2⟩ := Prod.mk.inj horig
                  exact hno_peb ⟨i, .regular, by simpa [h1, h2] using hi⟩
                | false =>
                  by_cases hwpts : w ∈ pts'
                  · exact hy_ex ⟨w, hwpts, horig⟩
                  · obtain ⟨i, m, hi⟩ := W₁.zero_peb w hσw hwpts
                    obtain ⟨h1, h2⟩ := Prod.mk.inj horig
                    exact hno_peb ⟨i, m, by simpa [h1, h2] using hi⟩
            have hnx₀ : σ' x₀ ≠ some false := fun h ↦ hno_orig x₀ (by simp [h]) ho₀
            have hnx₁ : σ' x₁ ≠ some false := fun h ↦ hno_orig x₁ (by simp [h]) ho₁
            have hr1 : 1 ≤ r := hpt_pos x₀ x₁ hx₀C hx₁C hx₀₁ hnx₀ hnx₁
            have hih := ihPt x₀ x₁ hx₀C hx₁C hx₀₁ hnx₀ hnx₁
            have hstep : (t - 1) + pts'.card = t + pts'.card - 1 := by omega
            have hfinish : ∀ z, twinOrigins z = (u, v) →
                ((assignDom (Function.update σ' z (some true))).card ≤ k →
                  ∀ {t' pts''},
                    TwinWitness (k := k) G H (Function.update σ' z (some true)) pts''
                      (t' + pts''.card) → t' ≤ r - 1) →
                t ≤ r := by
              intro z hzorig hrec
              have hznone : σ' z = none := by
                cases hσz : σ' z with
                | none => rfl
                | some b => exact absurd hzorig (hno_orig z (by simp [hσz]))
              let newPar : V → W → Bool := fun u' v' ↦
                if u' = u ∧ v' = v then twinParity z else W₁.par u' v'
              let σ'' := Function.update σ' z (some true)
              have hW'' : TwinWitness (k := k) G H σ'' pts' ((t - 1) + pts'.card) := by
                refine ⟨W₁.pos.place p u v .regular, newPar, ?_, W₁.pos_inj_place hno_peb, ?_, ?_,
                  ?_, ?_, hstep.symm ▸ hdup_next⟩
                · intro y hy
                  have hpt := W₁.pts_point y hy
                  have hyz : y ≠ z := fun heq ↦ by
                    have h1 := hpt.1
                    rw [heq, hznone] at h1
                    simp at h1
                  refine ⟨by simp [σ'', Function.update_of_ne hyz, hpt.1], fun w hw horig ↦ ?_⟩
                  by_cases hwz : w = z
                  · subst hwz
                    exact absurd (horig.symm.trans hzorig) (hno_orig y (by simp [hpt.1]))
                  · simp only [σ'', Function.update_of_ne hwz] at hw
                    exact hpt.2 w hw horig
                · intro i u' v' m hi
                  by_cases hip : i = p
                  · subst hip
                    simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨rfl, rfl, _⟩ := hi
                    exact ⟨z, by simp [σ''], fun h ↦ by
                      have := (W₁.pts_point z h).1; rw [hznone] at this; simp at this, hzorig⟩
                  · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                    obtain ⟨w, hwdom, hwpts, hworig⟩ := W₁.pos_dom i u' v' m hi
                    have hwz : w ≠ z := fun heq ↦ by rw [heq, hznone] at hwdom; simp at hwdom
                    exact ⟨w, by simp [σ'', Function.update_of_ne hwz, hwdom], hwpts, hworig⟩
                · intro i u' v' hi w hw horig
                  by_cases hip : i = p
                  · subst hip
                    simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨rfl, rfl, _⟩ := hi
                    by_cases hwz : w = z
                    · subst hwz; simp [σ'', newPar]
                    · simp only [σ'', Function.update_of_ne hwz] at hw
                      exact absurd horig (hno_orig w hw)
                  · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
                    have hne_uv : ¬ (u' = u ∧ v' = v) := fun ⟨h1, h2⟩ ↦
                      hno_peb ⟨i, .regular, h1 ▸ h2 ▸ hi⟩
                    have hwz : w ≠ z := fun heq ↦
                      hne_uv (Prod.mk.inj (by rw [heq] at horig; exact horig.symm.trans hzorig))
                    simp only [σ'', Function.update_of_ne hwz, newPar, hne_uv, ite_false] at hw ⊢
                    exact W₁.reg_par i u' v' hi w hw horig
                · intro w hw
                  by_cases hwz : w = z
                  · subst hwz
                    obtain ⟨h1, h2⟩ := Prod.mk.inj hzorig
                    exact ⟨p, by simp [BlockingPos.place_apply, h1, h2]⟩
                  · simp only [σ'', Function.update_of_ne hwz] at hw
                    obtain ⟨i, hi⟩ := W₁.one_reg w hw
                    have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                    exact ⟨i, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
                · intro w hw hwnot
                  by_cases hwz : w = z
                  · subst hwz; simp [σ''] at hw
                  · simp only [σ'', Function.update_of_ne hwz] at hw
                    obtain ⟨i, m, hi⟩ := W₁.zero_peb w hw hwnot
                    have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
                    exact ⟨i, m, by simp [BlockingPos.place_apply, Function.update_of_ne hip, hi]⟩
              have hle := hrec (card_assignDom_update_le hk hcard z true) hW''
              omega
            cases hch : choice x₀ x₁
            · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hih
              exact hfinish x₁ ho₁ hih
            · simp only [hch, ↓reduceIte] at hih
              exact hfinish x₀ ho₀ hih
      rcases isColorClause_iff.1 hC with ⟨⟨u, a⟩, rfl⟩ | ⟨⟨v, b⟩, rfl⟩
      · obtain ⟨v, hv⟩ := hdup_succ.regularLeft p u
        have hvcol : H.color v = G.color u :=
          (hv.partialIso.regularPart_iso.color_eq
            (BlockingPos.regularPart_eq_some
              (by rw [BlockingPos.place_apply, Function.update_self]))).symm
        exact hhandle u v ((u, a), (v, false)) ((u, a), (v, true))
          ((mem_rowColorClause G.twinned H.twinned (u, a)).2 ⟨(v, false), by simpa using hvcol,
            rfl⟩)
          ((mem_rowColorClause G.twinned H.twinned (u, a)).2 ⟨(v, true), by simpa using hvcol, rfl⟩)
          rfl rfl (by cases a <;> simp [twinParity]) hv
      · obtain ⟨u, hu⟩ := hdup_succ.regularRight p v
        have hucol : G.color u = H.color v :=
          hu.partialIso.regularPart_iso.color_eq
            (BlockingPos.regularPart_eq_some (i := p) (by simp [BlockingPos.place_apply]))
        exact hhandle u v ((u, false), (v, b)) ((u, true), (v, b))
          ((mem_colColorClause G.twinned H.twinned (v, b)).2 ⟨(u, false), by simpa using hucol,
            rfl⟩)
          ((mem_colColorClause G.twinned H.twinned (v, b)).2 ⟨(u, true), by simpa using hucol, rfl⟩)
          rfl rfl (by cases b <;> simp [twinParity]) hu

/-- **Lemma `lem:duplicator-blocking-to-delayer`** (`arXiv:2407.17947`, Section 4 & Appendix B):
for `k ≥ 2` and finite colored graphs `G, H`, if `G ≃_B^{k, r} H`, then Delayer has an `r`-point
strategy in the `k`-narrow Prover–Delayer game on `X(G), X(H)`. -/
theorem duplicator_blocking_to_delayer {k r : ℕ} (hk : 2 ≤ k)
    {G : ColoredGraph V} {H : ColoredGraph W} (hblk : BlockingEquiv k r G H) :
    DelayerHasStrategy G.twinned H.twinned k r emptyAssign := by
  rw [delayerHasStrategy_iff]
  intro p hp hpw
  have hW : TwinWitness (k := k) G H emptyAssign ∅
      (r + (∅ : Finset ((V × Bool) × (W × Bool))).card) := by
    refine ⟨BlockingPos.empty, fun _ _ ↦ false, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ _ _ _ _ _ _ h ↦ by simp [BlockingPos.empty_apply] at h,
      fun _ _ _ _ h ↦ by simp [BlockingPos.empty_apply] at h,
      fun _ _ _ h ↦ by simp [BlockingPos.empty_apply] at h,
      fun _ h ↦ by simp [emptyAssign_apply] at h,
      fun _ h ↦ by simp [emptyAssign_apply] at h, by simpa using blockingEquiv_iff.1 hblk⟩
  have hdom : (assignDom (emptyAssign (V := V × Bool) (W := W × Bool))).card ≤ k := by
    have : assignDom (emptyAssign (V := V × Bool) (W := W × Bool)) = ∅ := by
      ext x; simp [mem_assignDom, emptyAssign_apply]
    rw [this]; simp
  have hle := witness_implies_points (by omega) hpw hdom hW
  omega

/-- **Theorem `cor: block_to_lb`** (`arXiv:2407.17947`, Section 4):
for `k ≥ 1`, `r ∈ ℕ`, and finite colored graphs `G, H`, if `G ≃_B^{k+1, r} H`, then every
`k`-narrow tree-like resolution refutation of `ISO(X(G), X(H))` has size at least `2 ^ r`. -/
theorem block_to_lb {k r : ℕ} (hk : 1 ≤ k) {G : ColoredGraph V} {H : ColoredGraph W}
    (hblk : BlockingEquiv (k + 1) r G H)
    (π : NarrowDerivation (isoCNF G.twinned H.twinned) []) (hnw : π.narrowWidth ≤ k) :
    2 ^ r ≤ π.size :=
  pow_le_size_of_delayerHasStrategy hk
    (duplicator_blocking_to_delayer (k := k + 1) (by omega) hblk) π hnw

end DuplicatorToDelayer

end Papers.arxiv_2407_17947
