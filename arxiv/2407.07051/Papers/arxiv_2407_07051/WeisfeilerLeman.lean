module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.WeisfeilerLemanClosed
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weisfeiler-Leman Dimension of Induced Subgraph Counts (Section 6)

This module formalizes the main theorems of Section 6 of Curticapean and Neuen (`arXiv:2407.07051`)
unconditionally under standard Lean axioms:

* **Independent-set quotients, partition-lattice Möbius inversion, and Lovász linear independence**
  of `#Hom(F → ⋆)` (`linear_independent_homCount`).
* **Theorem 6.2 (`thm:wl-dimension-graph-motif`, Lanzinger–Barceló / Neuen 2024)**: The WL
  dimension of a finite non-zero linear combination of pairwise non-isomorphic homomorphism counts
  equals the maximum treewidth of its constituent patterns (`wlDim_graphMotif`).
* **Lemma 6.3 (`lem:ind-to-hom-basis`, Curticapean–Dell–Marx 2017)**: Exact conversion of
  `#IndSub(Φ → ⋆)` to a homomorphism basis preserving nonzero alternating enumerators and quotient
  support (`indSubCount_hom_basis`).
* **Lemma 6.4 (`lem:wl-lower-bound-from-alternating-enumerator`)** and **Monotone WL Corollary**:
  `wlDim (#IndSub(Φ → ⋆)) > k / 4` for monotone non-`k`-trivial properties `Φ`
  (`wlDim_ge_of_altEnum_ne_zero`, `wlDim_monotone_gt_div_four`).
* **Lemma 6.6 (`lem:vertex-cover-quotient`)** and **Theorem 6.5 (`thm:wl-alleven`)**:
  `tw(F) ≤ vc(F) ≤ vc(H)` for quotients `F ⪯ H`, and `wlDim (#IndSub(Φ_even^{(k)} → ⋆)) = ⌊k / 2⌋`
  for all `k ≥ 2` (`treewidth_le_vertexCoverNum_of_isQuotient`, `wlDim_allEven`).
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph
open scoped BigOperators

/-! ### Categorical (Tensor) Product of Graphs -/

section TensorProduct

/-- The categorical (tensor) product `G ×g X` of two simple graphs. -/
private def tensorProd {V W : Type*} (G : SimpleGraph V) (X : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ X.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h.1⟩

private def homTensorProdEquiv {U V W : Type*} (F : SimpleGraph U) (G : SimpleGraph V)
    (X : SimpleGraph W) : (F →g tensorProd G X) ≃ (F →g G) × (F →g X) where
  toFun φ :=
    (⟨fun u => (φ u).1, fun h => (φ.map_rel h).1⟩,
     ⟨fun u => (φ u).2, fun h => (φ.map_rel h).2⟩)
  invFun p := ⟨fun u => (p.1 u, p.2 u), fun h => ⟨p.1.map_rel h, p.2.map_rel h⟩⟩
  left_inv φ := by ext u <;> rfl
  right_inv p := by rcases p with ⟨f, g⟩; ext u <;> rfl

private theorem card_hom_tensorProd {U V W : Type*} (F : SimpleGraph U) (G : SimpleGraph V)
    (X : SimpleGraph W) :
    Nat.card (F →g tensorProd G X) = Nat.card (F →g G) * Nat.card (F →g X) := by
  rw [Nat.card_congr (homTensorProdEquiv F G X), Nat.card_prod]

private theorem unlabeledHomCount_tensorProd (U : FiniteUnlabeledGraph) {V W : Type*}
    (G : SimpleGraph V) (X : SimpleGraph W) :
    unlabeledHomCount U (tensorProd G X) = unlabeledHomCount U G * unlabeledHomCount U X := by
  rcases U with ⟨n, u⟩
  induction u using Quotient.inductionOn with
  | _ F =>
    change unlabeledHomCount (toFiniteUnlabeled F) (tensorProd G X) =
      unlabeledHomCount (toFiniteUnlabeled F) G * unlabeledHomCount (toFiniteUnlabeled F) X
    rw [unlabeledHomCount_toFiniteUnlabeled, unlabeledHomCount_toFiniteUnlabeled,
      unlabeledHomCount_toFiniteUnlabeled]
    exact card_hom_tensorProd F G X

private theorem isHomIndistinguishable_tensorProd_right
    {ℱ : ∀ {U : Type}, SimpleGraph U → Prop} {V W X : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : SimpleGraph.IsHomIndistinguishable ℱ G H)
    (Y : SimpleGraph X) :
    SimpleGraph.IsHomIndistinguishable ℱ (tensorProd G Y) (tensorProd H Y) := by
  rw [isHomIndistinguishable_iff] at h ⊢
  intro U _ F hF
  rw [card_hom_tensorProd, card_hom_tensorProd, h F hF]

end TensorProduct

/-! ### Injective Homomorphisms, Quotients, Möbius Inversion, and Lovász Linear Independence -/

section QuotientsAndMobius

private theorem finite_setoid (V : Type*) [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V => s.r) fun _ _ h =>
    Setoid.ext fun u v => by simpa using congrFun (congrFun h u) v

@[instance_reducible]
private noncomputable def setoidFintype (V : Type*) [Fintype V] : Fintype (Setoid V) :=
  @Fintype.ofFinite _ (finite_setoid V)

private noncomputable def setoidFinset (V : Type*) [Fintype V] : Finset (Setoid V) :=
  @Finset.univ (Setoid V) (setoidFintype V)

private theorem mem_setoidFinset {V : Type*} [Fintype V] (ρ : Setoid V) :
    ρ ∈ setoidFinset V :=
  @Finset.mem_univ (Setoid V) (setoidFintype V) ρ

private noncomputable def indepPartitions {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Finset (Setoid V) := by
  classical exact (setoidFinset V).filter (IsIndepPartition H)

private theorem mem_indepPartitions {V : Type*} [Fintype V] {H : SimpleGraph V} {ρ : Setoid V} :
    ρ ∈ indepPartitions H ↔ IsIndepPartition H ρ := by
  classical
  simp [indepPartitions, mem_setoidFinset]

private theorem finite_graphIso {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Finite (G ≃g H) :=
  Finite.of_injective (fun e : G ≃g H => (e : V → W)) fun _ _ h =>
    RelIso.ext fun x => congrFun h x

/-- Injective graph homomorphisms `F →g G`. -/
private abbrev InjHom {W V : Type*} (F : SimpleGraph W) (G : SimpleGraph V) : Type _ :=
  {φ : F →g G // Function.Injective φ}

private theorem card_injHom_congr_left {W₁ W₂ V : Type*} {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : F₁ ≃g F₂) :
    Nat.card (InjHom F₁ G) = Nat.card (InjHom F₂ G) := by
  refine Nat.card_congr
    { toFun := fun ⟨φ, hφ⟩ => ⟨φ.comp e.symm.toHom, hφ.comp e.symm.injective⟩
      invFun := fun ⟨ψ, hψ⟩ => ⟨ψ.comp e.toHom, hψ.comp e.injective⟩
      left_inv := fun ⟨φ, _⟩ => Subtype.ext (by ext x; simp)
      right_inv := fun ⟨ψ, _⟩ => Subtype.ext (by ext x; simp) }

private theorem card_injHom_congr_right {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    Nat.card (InjHom F G₁) = Nat.card (InjHom F G₂) := by
  refine Nat.card_congr
    { toFun := fun ⟨φ, hφ⟩ => ⟨e.toHom.comp φ, e.injective.comp hφ⟩
      invFun := fun ⟨ψ, hψ⟩ => ⟨e.symm.toHom.comp ψ, e.symm.injective.comp hψ⟩
      left_inv := fun ⟨φ, _⟩ => Subtype.ext (by ext x; simp)
      right_inv := fun ⟨ψ, _⟩ => Subtype.ext (by ext x; simp) }

/-- Injective homomorphism count lifted to `FiniteUnlabeledGraph`. -/
private noncomputable def unlabeledInjHomCount (U : FiniteUnlabeledGraph) {V : Type*}
    (G : SimpleGraph V) : ℕ :=
  Quotient.liftOn U.2 (fun F => Nat.card (InjHom F G)) fun _ _ h => by
    obtain ⟨e⟩ := isoSetoid_mk_eq_iff.mp (Quotient.sound h)
    exact card_injHom_congr_left e

/-- Map any finite graph `H : SimpleGraph V` to its `FiniteUnlabeledGraph` class. -/
private noncomputable def finiteGraphClass {V : Type*} [Finite V] (H : SimpleGraph V) :
    FiniteUnlabeledGraph :=
  toFiniteUnlabeled (H.map (Finite.equivFin V).toEmbedding)

private theorem finiteGraphClass_iso {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ F : SimpleGraph (Fin (finiteGraphClass H).1),
      toFiniteUnlabeled F = finiteGraphClass H ∧ Nonempty (H ≃g F) :=
  ⟨H.map (Finite.equivFin V).toEmbedding, rfl, ⟨SimpleGraph.Iso.map (Finite.equivFin V) H⟩⟩

private theorem unlabeledHomCount_finiteGraphClass {V W : Type*} [Finite V]
    (H : SimpleGraph V) (X : SimpleGraph W) :
    unlabeledHomCount (finiteGraphClass H) X = Nat.card (H →g X) := by
  dsimp [finiteGraphClass]
  rw [unlabeledHomCount_toFiniteUnlabeled]
  exact (SimpleGraph.Iso.map (Finite.equivFin V) H).card_hom_left_eq.symm

private theorem unlabeledInjHomCount_finiteGraphClass {V W : Type*} [Finite V]
    (H : SimpleGraph V) (X : SimpleGraph W) :
    unlabeledInjHomCount (finiteGraphClass H) X = Nat.card (InjHom H X) :=
  (card_injHom_congr_left (SimpleGraph.Iso.map (Finite.equivFin V) H)).symm

private theorem finiteGraphClass_eq_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    finiteGraphClass G = finiteGraphClass H ↔ Nonempty (G ≃g H) := by
  rw [finiteGraphClass, finiteGraphClass, toFiniteUnlabeled_eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨(SimpleGraph.Iso.map _ G).trans (e.trans (SimpleGraph.Iso.map _ H).symm)⟩,
    fun ⟨e⟩ => ⟨(SimpleGraph.Iso.map _ G).symm.trans (e.trans (SimpleGraph.Iso.map _ H))⟩⟩

private theorem finiteGraphClass_fin {k : ℕ} (H : SimpleGraph (Fin k)) :
    finiteGraphClass H = toFiniteUnlabeled H := by
  rw [finiteGraphClass, toFiniteUnlabeled_eq_iff]
  exact ⟨(SimpleGraph.Iso.map (Finite.equivFin (Fin k)) H).symm⟩

/-- The kernel of any graph homomorphism is an independent-set partition. -/
private theorem isIndepPartition_ker {V W : Type*} {H : SimpleGraph V} {X : SimpleGraph W}
    (φ : H →g X) : IsIndepPartition H (Setoid.ker φ) := by
  intro u v hEq huv
  have hadj := φ.map_rel huv
  rw [hEq] at hadj
  exact X.loopless.irrefl _ hadj

/-- Homomorphisms `φ : H →g X` with kernel `ρ` correspond bijectively to injective homomorphisms
`quotientGraph H ρ →g X`. -/
private def homWithKerEquivInjHom {V W : Type*} {H : SimpleGraph V} {X : SimpleGraph W}
    (ρ : Setoid V) (hρ : IsIndepPartition H ρ) :
    {φ : H →g X // Setoid.ker φ = ρ} ≃ InjHom (quotientGraph H ρ) X where
  toFun := fun ⟨φ, hker⟩ =>
    have hresp : ∀ u v : V, ρ.r u v → φ u = φ v := fun u v h => by
      have : (Setoid.ker φ).r u v := hker ▸ h
      exact this
    let f : Quotient ρ → W := Quotient.lift φ hresp
    ⟨⟨f, by
        rintro a b ⟨_, u, v, rfl, rfl, huv⟩
        exact φ.map_rel huv⟩,
     by
        intro a b hab
        induction a using Quotient.inductionOn with
        | _ u =>
          induction b using Quotient.inductionOn with
          | _ v =>
            have hEq : φ u = φ v := hab
            have hr : ρ.r u v := hker ▸ hEq
            exact Quotient.sound hr⟩
  invFun := fun ⟨ψ, hψ⟩ =>
    let φ : H →g X :=
      ⟨fun v => ψ (Quotient.mk ρ v), fun {u v} huv => by
        apply ψ.map_rel
        refine ⟨fun hEq => hρ (Quotient.exact hEq) huv, u, v, rfl, rfl, huv⟩⟩
    ⟨φ, by
      ext u v
      change ψ (Quotient.mk ρ u) = ψ (Quotient.mk ρ v) ↔ ρ.r u v
      rw [hψ.eq_iff, Quotient.eq]⟩
  left_inv := fun ⟨φ, _⟩ => by
    apply Subtype.ext; ext v; rfl
  right_inv := fun ⟨ψ, _⟩ => by
    apply Subtype.ext
    ext a
    induction a using Quotient.inductionOn with
    | _ v => rfl

/-- Homomorphism decomposition over independent-set partitions:
`#Hom(H → X) = ∑_{ρ ∈ IndPart(H)} #InjHom(H / ρ → X)`. -/
private theorem card_hom_eq_sum_indepPartition {V W : Type*} [Fintype V] [Finite W]
    (H : SimpleGraph V) (X : SimpleGraph W) :
    Nat.card (H →g X) =
      ∑ ρ ∈ indepPartitions H, Nat.card (InjHom (quotientGraph H ρ) X) := by
  classical
  let _ : Fintype (H →g X) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun φ : H →g X => Setoid.ker φ)
      (t := indepPartitions H)
      (fun φ _ => mem_indepPartitions.mpr (isIndepPartition_ker φ))]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [← Finset.card_eq_sum_ones, Nat.card_congr (homWithKerEquivInjHom ρ
    (mem_indepPartitions.mp hρ)).symm]
  let _ : Fintype {φ : H →g X // Setoid.ker φ = ρ} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Quotient of `H` by `⊥` is isomorphic to `H`. -/
private def quotientGraphBotIso {V : Type*} (H : SimpleGraph V) :
    quotientGraph H ⊥ ≃g H where
  toFun := Quotient.lift id fun _ _ h => h
  invFun := Quotient.mk ⊥
  left_inv := fun a => by induction a using Quotient.inductionOn with | _ v => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ u =>
      induction b using Quotient.inductionOn with
      | _ v =>
        change H.Adj u v ↔ Quotient.mk ⊥ u ≠ Quotient.mk ⊥ v ∧
          ∃ x y, Quotient.mk ⊥ x = Quotient.mk ⊥ u ∧ Quotient.mk ⊥ y = Quotient.mk ⊥ v ∧ H.Adj x y
        constructor
        · intro huv
          exact ⟨fun h => huv.ne (Quotient.exact h), u, v, rfl, rfl, huv⟩
        · rintro ⟨_, x, y, hx, hy, hxy⟩
          rw [← Quotient.exact hx, ← Quotient.exact hy]
          exact hxy

/-- If `ρ ≤ σ` in `Setoid V`, the induced setoid `σ / ρ` on `Quotient ρ`. -/
private def setoidQuot {V : Type*} {ρ σ : Setoid V} (hle : ρ ≤ σ) : Setoid (Quotient ρ) where
  r := Quotient.lift₂ σ.r fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => σ.trans (σ.symm (hle h1)) (σ.trans h (hle h2)),
      fun h => σ.trans (hle h1) (σ.trans h (σ.symm (hle h2)))⟩
  iseqv :=
    ⟨fun a => by induction a using Quotient.inductionOn with | _ u => exact σ.refl u,
     fun {a b} h => by
       induction a using Quotient.inductionOn with | _ u =>
       induction b using Quotient.inductionOn with | _ v => exact σ.symm h,
     fun {a b c} h1 h2 => by
       induction a using Quotient.inductionOn with | _ u =>
       induction b using Quotient.inductionOn with | _ v =>
       induction c using Quotient.inductionOn with | _ w => exact σ.trans h1 h2⟩

/-- Bijection between `{σ : Setoid V // ρ ≤ σ}` and `Setoid (Quotient ρ)`. -/
private def setoidAboveEquiv {V : Type*} (ρ : Setoid V) :
    {σ : Setoid V // ρ ≤ σ} ≃ Setoid (Quotient ρ) where
  toFun := fun ⟨_, hle⟩ => setoidQuot hle
  invFun τ :=
    ⟨{ r := fun u v => τ.r (Quotient.mk ρ u) (Quotient.mk ρ v)
       iseqv := ⟨fun u => τ.refl _, fun h => τ.symm h, fun h1 h2 => τ.trans h1 h2⟩ },
     fun {u v} h => by dsimp only; rw [Quotient.sound h]⟩
  left_inv := fun ⟨σ, _⟩ => by apply Subtype.ext; ext u v; rfl
  right_inv := fun τ => by
    ext a b
    induction a using Quotient.inductionOn with | _ u =>
    induction b using Quotient.inductionOn with | _ v => rfl

/-- When `ρ ≤ σ`, `(H / ρ) / (σ / ρ) ≃g H / σ`. -/
private def quotientGraphQuotIso {V : Type*} (H : SimpleGraph V) {ρ σ : Setoid V}
    (hle : ρ ≤ σ) :
    quotientGraph (quotientGraph H ρ) (setoidQuot hle) ≃g quotientGraph H σ where
  toFun := Quotient.lift (Quotient.lift (Quotient.mk σ) fun _ _ h => Quotient.sound (hle h))
    fun a b hab => by
      induction a using Quotient.inductionOn with | _ u =>
      induction b using Quotient.inductionOn with | _ v =>
      exact Quotient.sound hab
  invFun := Quotient.lift (fun v => Quotient.mk (setoidQuot hle) (Quotient.mk ρ v))
    fun _ _ h => Quotient.sound h
  left_inv := fun x => by
    induction x using Quotient.inductionOn with | _ a =>
    induction a using Quotient.inductionOn with | _ v => rfl
  right_inv := fun x => by
    induction x using Quotient.inductionOn with | _ v => rfl
  map_rel_iff' := by
    intro x y
    induction x using Quotient.inductionOn with | _ a =>
    induction a using Quotient.inductionOn with | _ u =>
    induction y using Quotient.inductionOn with | _ b =>
    induction b using Quotient.inductionOn with | _ v =>
    change (quotientGraph H σ).Adj (Quotient.mk σ u) (Quotient.mk σ v) ↔
      (quotientGraph (quotientGraph H ρ) (setoidQuot hle)).Adj
        (Quotient.mk (setoidQuot hle) (Quotient.mk ρ u))
        (Quotient.mk (setoidQuot hle) (Quotient.mk ρ v))
    constructor
    · rintro ⟨hne, u', v', hu', hv', hadj⟩
      have hne' : Quotient.mk (setoidQuot hle) (Quotient.mk ρ u) ≠
          Quotient.mk (setoidQuot hle) (Quotient.mk ρ v) := fun h =>
        hne (@Quotient.sound _ σ _ _ (@Quotient.exact _ (setoidQuot hle) _ _ h))
      refine ⟨hne', Quotient.mk ρ u', Quotient.mk ρ v',
        @Quotient.sound _ (setoidQuot hle) _ _ (@Quotient.exact _ σ _ _ hu'),
        @Quotient.sound _ (setoidQuot hle) _ _ (@Quotient.exact _ σ _ _ hv'), ?_⟩
      refine ⟨fun hEq => hne' ?_, u', v', rfl, rfl, hadj⟩
      have h1 : σ.r u' u := @Quotient.exact _ σ _ _ hu'
      have h2 : σ.r v' v := @Quotient.exact _ σ _ _ hv'
      have h3 : σ.r u' v' := hle (@Quotient.exact _ ρ _ _ hEq)
      exact @Quotient.sound _ (setoidQuot hle) _ _ (σ.trans (σ.symm h1) (σ.trans h3 h2))
    · rintro ⟨hne, a', b', ha', hb', _, u', v', hu', hv', hadj⟩
      refine ⟨fun hEq => hne (@Quotient.sound _ (setoidQuot hle) _ _ (@Quotient.exact _ σ _ _ hEq)),
        u', v', ?_, ?_, hadj⟩
      · have h1 : σ.r u' u := by
          have : (setoidQuot hle).r a' (Quotient.mk ρ u) :=
            @Quotient.exact _ (setoidQuot hle) _ _ ha'
          rw [← hu'] at this; exact this
        exact @Quotient.sound _ σ _ _ h1
      · have h2 : σ.r v' v := by
          have : (setoidQuot hle).r b' (Quotient.mk ρ v) :=
            @Quotient.exact _ (setoidQuot hle) _ _ hb'
          rw [← hv'] at this; exact this
        exact @Quotient.sound _ σ _ _ h2

private theorem isIndepPartition_setoidQuot_iff {V : Type*} {H : SimpleGraph V}
    {ρ σ : Setoid V} (hle : ρ ≤ σ) (hρ : IsIndepPartition H ρ) :
    IsIndepPartition (quotientGraph H ρ) (setoidQuot hle) ↔ IsIndepPartition H σ := by
  constructor
  · intro h u v hσ huv
    have hne : Quotient.mk ρ u ≠ Quotient.mk ρ v := fun hEq => hρ (Quotient.exact hEq) huv
    exact h hσ ⟨hne, u, v, rfl, rfl, huv⟩
  · intro hσ a b hab ⟨_, u, v, hu, hv, huv⟩
    have h1 : σ.r u v := by
      have : (setoidQuot hle).r (Quotient.mk ρ u) (Quotient.mk ρ v) := by rwa [hu, hv]
      exact this
    exact hσ h1 huv

private noncomputable def indepPartitionsAbove {V : Type*} [Fintype V] (H : SimpleGraph V)
    (ρ : Setoid V) : Finset (Setoid V) := by
  classical exact (indepPartitions H).filter fun σ => ρ ≤ σ

private theorem mem_indepPartitionsAbove {V : Type*} [Fintype V] {H : SimpleGraph V}
    {ρ σ : Setoid V} : σ ∈ indepPartitionsAbove H ρ ↔ IsIndepPartition H σ ∧ ρ ≤ σ := by
  classical
  simp [indepPartitionsAbove, mem_indepPartitions]

/-- Homomorphism count from `H / ρ` decomposes over independent-set partitions `σ ≥ ρ`. -/
private theorem card_hom_quotientGraph_eq_sum {V W : Type*} [Fintype V] [Finite W]
    (H : SimpleGraph V) (X : SimpleGraph W) {ρ : Setoid V} (hρ : IsIndepPartition H ρ) :
    Nat.card (quotientGraph H ρ →g X) =
      ∑ σ ∈ indepPartitionsAbove H ρ, Nat.card (InjHom (quotientGraph H σ) X) := by
  classical
  let _ : Fintype (Quotient ρ) := Fintype.ofFinite _
  rw [card_hom_eq_sum_indepPartition (quotientGraph H ρ) X]
  symm
  refine Finset.sum_bij (fun σ hσ => setoidQuot (mem_indepPartitionsAbove.mp hσ).2) ?_ ?_ ?_ ?_
  · intro σ hσ
    rcases mem_indepPartitionsAbove.mp hσ with ⟨hσind, hle⟩
    exact mem_indepPartitions.mpr ((isIndepPartition_setoidQuot_iff hle hρ).mpr hσind)
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have h1 := (mem_indepPartitionsAbove.mp hσ₁).2
    have h2 := (mem_indepPartitionsAbove.mp hσ₂).2
    have := (setoidAboveEquiv ρ).injective (a₁ := ⟨σ₁, h1⟩) (a₂ := ⟨σ₂, h2⟩) hEq
    exact congrArg Subtype.val this
  · intro τ hτ
    obtain ⟨⟨σ, hle⟩, hσ⟩ := (setoidAboveEquiv ρ).surjective τ
    have hτind : IsIndepPartition (quotientGraph H ρ) τ := mem_indepPartitions.mp hτ
    rw [← hσ] at hτind
    have hσind : IsIndepPartition H σ := (isIndepPartition_setoidQuot_iff hle hρ).mp hτind
    exact ⟨σ, mem_indepPartitionsAbove.mpr ⟨hσind, hle⟩, hσ⟩
  · intro σ hσ
    exact (card_injHom_congr_left (quotientGraphQuotIso H
      (mem_indepPartitionsAbove.mp hσ).2)).symm

/-- Recursive Möbius function on a finite `PartialOrder` `α` (used on `Setoid (Fin k)`). -/
private noncomputable def finPosetMobiusAux {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] : ℕ → α → α → ℤ
  | 0, _, _ => 0
  | n + 1, x, y =>
    if x = y then 1
    else if x < y then
      -∑ z ∈ (Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z < y), finPosetMobiusAux n x z
    else 0

private theorem finPosetMobiusAux_eq_of_card_le {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] :
    ∀ (n m : ℕ) (x y : α),
      ((Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ y)).card ≤ n →
      ((Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ y)).card ≤ m →
      finPosetMobiusAux n x y = finPosetMobiusAux m x y
  | 0, 0, _, _, _, _ => rfl
  | 0, m + 1, x, y, hn, _ => by
    have hemp : ¬x ≤ y := fun hxy => by
      have hpos : 0 < ((Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ y)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩⟩
      omega
    have hne : x ≠ y := fun h => hemp (h ▸ le_rfl)
    have hlt : ¬x < y := fun h => hemp h.le
    simp [finPosetMobiusAux, hne, hlt]
  | n + 1, 0, x, y, _, hm => by
    have hemp : ¬x ≤ y := fun hxy => by
      have hpos : 0 < ((Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ y)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩⟩
      omega
    have hne : x ≠ y := fun h => hemp (h ▸ le_rfl)
    have hlt : ¬x < y := fun h => hemp h.le
    simp [finPosetMobiusAux, hne, hlt]
  | n + 1, m + 1, x, y, hn, hm => by
    dsimp only [finPosetMobiusAux]
    split_ifs with hxy hlt
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      rcases (Finset.mem_filter.mp hz).2 with ⟨hxz, hzy⟩
      have hssub : (Finset.univ : Finset α).filter (fun w => x ≤ w ∧ w ≤ z) ⊂
          (Finset.univ : Finset α).filter (fun w => x ≤ w ∧ w ≤ y) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun hEq => ?_⟩
        · rcases (Finset.mem_filter.mp hw).2 with ⟨hxw, hwz⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw, hwz.trans hzy.le⟩
        · have hy : y ∈ (Finset.univ : Finset α).filter (fun w => x ≤ w ∧ w ≤ z) := by
            rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le, le_rfl⟩
          exact not_le_of_gt hzy (Finset.mem_filter.mp hy).2.2
      have hcard_lt := Finset.card_lt_card hssub
      exact finPosetMobiusAux_eq_of_card_le n m x z (by omega) (by omega)
    · rfl

private noncomputable def finPosetMobius {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] (x y : α) : ℤ :=
  finPosetMobiusAux (Fintype.card α + 1) x y

private theorem finPosetMobius_self {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] (x : α) : finPosetMobius x x = 1 := by
  simp [finPosetMobius, finPosetMobiusAux]

private theorem finPosetMobius_sum_interval {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] {x y : α} (hxy : x ≤ y) :
    ∑ z ∈ (Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ y), finPosetMobius x z =
      if x = y then 1 else 0 := by
  by_cases heq : x = y
  · subst heq
    have hfilt : (Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ x) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        le_antisymm_iff]
      exact and_comm
    simp [hfilt, finPosetMobius_self]
  · simp only [heq, ↓reduceIte]
    have hlt : x < y := lt_of_le_of_ne hxy heq
    have hsplit : (Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z ≤ y) =
        insert y ((Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z < y)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hxz, hzy⟩
        rcases eq_or_lt_of_le hzy with rfl | hlt'
        · exact Or.inl rfl
        · exact Or.inr ⟨hxz, hlt'⟩
      · rintro (rfl | ⟨hxz, hlt'⟩)
        · exact ⟨hxy, le_rfl⟩
        · exact ⟨hxz, hlt'.le⟩
    have hnot : y ∉ (Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z < y) := by
      simp
    rw [hsplit, Finset.sum_insert hnot]
    have hy_eq : finPosetMobius x y =
        -∑ z ∈ (Finset.univ : Finset α).filter (fun z => x ≤ z ∧ z < y), finPosetMobius x z := by
      unfold finPosetMobius
      dsimp only [finPosetMobiusAux]
      simp only [heq, hlt, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hcard_le : ((Finset.univ : Finset α).filter (fun w => x ≤ w ∧ w ≤ z)).card ≤
          Fintype.card α := Finset.card_le_univ _
      exact finPosetMobiusAux_eq_of_card_le (Fintype.card α) (Fintype.card α + 1) x z
        hcard_le (by omega)
    rw [hy_eq, neg_add_cancel]

/-- General Möbius inversion on any finite `PartialOrder` `α` (upward form). -/
private theorem finPoset_mobius_inversion {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] (g : α → ℤ) (x : α) :
    ∑ y ∈ (Finset.univ : Finset α).filter (fun y => x ≤ y),
        finPosetMobius x y * ∑ z ∈ (Finset.univ : Finset α).filter (fun z => y ≤ z), g z =
      g x := by
  simp_rw [Finset.mul_sum]
  have hswap :
      ∑ y ∈ (Finset.univ : Finset α).filter (fun y => x ≤ y),
        ∑ z ∈ (Finset.univ : Finset α).filter (fun z => y ≤ z), finPosetMobius x y * g z =
      ∑ z ∈ (Finset.univ : Finset α).filter (fun z => x ≤ z),
        (∑ y ∈ (Finset.univ : Finset α).filter (fun y => x ≤ y ∧ y ≤ z),
          finPosetMobius x y) * g z := by
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    have hlhs : ∀ y : α,
        (if x ≤ y then ∑ z : α, if y ≤ z then finPosetMobius x y * g z else 0 else 0) =
          ∑ z : α, if x ≤ y ∧ y ≤ z then finPosetMobius x y * g z else 0 := fun y => by
      by_cases h : x ≤ y <;> simp [h]
    have hrhs : ∀ z : α,
        (if x ≤ z then ∑ y : α, if x ≤ y ∧ y ≤ z then finPosetMobius x y * g z else 0 else 0) =
          ∑ y : α, if x ≤ y ∧ y ≤ z then finPosetMobius x y * g z else 0 := fun z => by
      by_cases h : x ≤ z
      · simp [h]
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with h'
        · exact (h (h'.1.trans h'.2)).elim
        · rfl
    simp_rw [hlhs, hrhs]
    exact Finset.sum_comm
  rw [hswap]
  have hsimp :
      ∑ z ∈ (Finset.univ : Finset α).filter (fun z => x ≤ z),
        (∑ y ∈ (Finset.univ : Finset α).filter (fun y => x ≤ y ∧ y ≤ z),
          finPosetMobius x y) * g z =
      ∑ z ∈ (Finset.univ : Finset α).filter (fun z => x ≤ z),
        if x = z then g z else 0 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [finPosetMobius_sum_interval (Finset.mem_filter.mp hz).2]
    split_ifs <;> simp
  rw [hsimp, Finset.sum_eq_single x]
  · simp
  · intro z _ hzx; simp [hzx.symm]
  · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)).elim

private noncomputable def setoidMobius {V : Type*} [Fintype V] (ρ σ : Setoid V) : ℤ := by
  classical
  let _ : Fintype (Setoid V) := setoidFintype V
  exact finPosetMobius ρ σ

private theorem setoidMobius_self {V : Type*} [Fintype V] (ρ : Setoid V) :
    setoidMobius ρ ρ = 1 := by
  classical
  let _ : Fintype (Setoid V) := setoidFintype V
  unfold setoidMobius
  exact finPosetMobius_self ρ

/-- Express `#InjHom(H → X)` as an integer linear combination of `#Hom(H / ρ → X)` over
independent-set partitions `ρ` of `H`, with coefficient `1` on `ρ = ⊥`. -/
private theorem card_injHom_eq_sum_mobius_hom {V W : Type*} [Fintype V] [Finite W]
    (H : SimpleGraph V) (X : SimpleGraph W) :
    (Nat.card (InjHom H X) : ℤ) =
      ∑ ρ ∈ indepPartitions H,
        setoidMobius (⊥ : Setoid V) ρ * (Nat.card (quotientGraph H ρ →g X) : ℤ) := by
  classical
  let _ : Fintype (Setoid V) := setoidFintype V
  let g : Setoid V → ℤ := fun σ =>
    if IsIndepPartition H σ then (Nat.card (InjHom (quotientGraph H σ) X) : ℤ) else 0
  have hbot_ind : IsIndepPartition H (⊥ : Setoid V) := fun u v h huv => huv.ne h
  have hinv := finPoset_mobius_inversion g (⊥ : Setoid V)
  have hgx : g (⊥ : Setoid V) = (Nat.card (InjHom H X) : ℤ) := by
    simp only [g, hbot_ind, ↓reduceIte]
    exact congrArg Nat.cast (card_injHom_congr_left (quotientGraphBotIso H))
  rw [hgx] at hinv
  rw [← hinv]
  have hfilt_bot : (Finset.univ : Finset (Setoid V)).filter (fun y => (⊥ : Setoid V) ≤ y) =
      Finset.univ := by ext y; simp
  rw [hfilt_bot]
  have hsub : indepPartitions H ⊆ Finset.univ := Finset.subset_univ _
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    change setoidMobius ⊥ ρ * _ = setoidMobius ⊥ ρ * _
    congr 1
    have hρind : IsIndepPartition H ρ := mem_indepPartitions.mp hρ
    rw [card_hom_quotientGraph_eq_sum H X hρind, Nat.cast_sum]
    have hsub2 : indepPartitionsAbove H ρ ⊆ (Finset.univ : Finset (Setoid V)).filter (fun z => ρ ≤
      z) := by
      intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_indepPartitionsAbove.mp hσ).2⟩
    rw [← Finset.sum_subset hsub2]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      simp [g, (mem_indepPartitionsAbove.mp hσ).1]
    · intro σ hσ hnot
      have hle : ρ ≤ σ := (Finset.mem_filter.mp hσ).2
      have hσni : ¬IsIndepPartition H σ := fun h =>
        hnot (mem_indepPartitionsAbove.mpr ⟨h, hle⟩)
      simp [g, hσni]
  · intro ρ _ hρnot
    have hρni : ¬IsIndepPartition H ρ := fun h => hρnot (mem_indepPartitions.mpr h)
    have hsum0 : ∑ z ∈ (Finset.univ : Finset (Setoid V)).filter (fun z => ρ ≤ z), g z = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hle : ρ ≤ σ := (Finset.mem_filter.mp hσ).2
      have hσni : ¬IsIndepPartition H σ := fun hσind => hρni fun u v huv => hσind (hle huv)
      simp [g, hσni]
    rw [hsum0, mul_zero]

/-- An injective homomorphism between finite graphs with the same vertex count and edge count is a
graph isomorphism. -/
private theorem iso_of_injHom_of_card_eq {k : ℕ} {F G : SimpleGraph (Fin k)}
    (φ : InjHom F G) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (hedge : F.edgeFinset.card = G.edgeFinset.card) : Nonempty (F ≃g G) := by
  classical
  have hbij : Function.Bijective φ.1 := (Finite.injective_iff_bijective).mp φ.2
  let e : Fin k ≃ Fin k := Equiv.ofBijective φ.1 hbij
  let emb : Sym2 (Fin k) ↪ Sym2 (Fin k) := sym2MapEmbedding e.toEmbedding
  have hsub : F.edgeFinset.map emb ⊆ G.edgeFinset := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨b, hb, rfl⟩
    induction b using Sym2.ind with
    | _ u v =>
      rw [sym2MapEmbedding_apply, Sym2.map_mk]
      exact SimpleGraph.mem_edgeFinset.mpr (φ.1.map_rel (SimpleGraph.mem_edgeFinset.mp hb))
  have hEq : F.edgeFinset.map emb = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hedge])
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} => ?_ }⟩
  constructor
  · intro huv
    have hmem : s(e u, e v) ∈ F.edgeFinset.map emb := by
      rw [hEq]; exact SimpleGraph.mem_edgeFinset.mpr huv
    rcases Finset.mem_map.mp hmem with ⟨b, hb, hbEq⟩
    rw [sym2MapEmbedding_apply] at hbEq
    have hbeq : b = s(u, v) := Sym2.map.injective e.injective hbEq
    exact SimpleGraph.mem_edgeFinset.mp (hbeq ▸ hb)
  · exact fun huv => φ.1.map_rel huv

/-- Linear independence of injective homomorphism counts `#InjHom(F → ⋆)`. -/
private theorem linear_independent_injHomCount (S : Finset FiniteUnlabeledGraph)
    (d : FiniteUnlabeledGraph → ℝ)
    (hzero : ∀ (n : ℕ) (X : SimpleGraph (Fin n)),
      ∑ F ∈ S, d F * (unlabeledInjHomCount F X : ℝ) = 0) :
    ∀ F ∈ S, d F = 0 := by
  classical
  by_contra hall
  push Not at hall
  let T : Finset FiniteUnlabeledGraph := S.filter fun F => d F ≠ 0
  have hTne : T.Nonempty := by
    obtain ⟨F, hFS, hFd⟩ := hall
    exact ⟨F, Finset.mem_filter.mpr ⟨hFS, hFd⟩⟩
  obtain ⟨F₁, hF₁T, hF₁min⟩ := T.exists_min_image (fun F => F.1) hTne
  let Tmin : Finset FiniteUnlabeledGraph := T.filter fun F => F.1 = F₁.1
  have hTmin_ne : Tmin.Nonempty := ⟨F₁, Finset.mem_filter.mpr ⟨hF₁T, rfl⟩⟩
  obtain ⟨F₀, hF₀Tm, hF₀emin⟩ := Tmin.exists_min_image unlabeledEdgeCount hTmin_ne
  have hF₀T : F₀ ∈ T := (Finset.mem_filter.mp hF₀Tm).1
  have hF₀n : F₀.1 = F₁.1 := (Finset.mem_filter.mp hF₀Tm).2
  have hF₀d : d F₀ ≠ 0 := (Finset.mem_filter.mp hF₀T).2
  have hF₀S : F₀ ∈ S := (Finset.mem_filter.mp hF₀T).1
  -- Pick a representative `X₀ : SimpleGraph (Fin F₀.1)` of `F₀`.
  obtain ⟨X₀, hX₀⟩ := Quotient.exists_rep F₀.2
  have hF₀_eq : toFiniteUnlabeled X₀ = F₀ := Sigma.ext rfl (heq_of_eq hX₀)
  have hsum := hzero F₀.1 X₀
  have hother : ∀ F ∈ S, F ≠ F₀ → d F * (unlabeledInjHomCount F X₀ : ℝ) = 0 := by
    intro F hFS hFne
    by_cases hdF : d F = 0
    · rw [hdF, zero_mul]
    · have hFT : F ∈ T := Finset.mem_filter.mpr ⟨hFS, hdF⟩
      suffices h0 : unlabeledInjHomCount F X₀ = 0 by rw [h0, Nat.cast_zero, mul_zero]
      obtain ⟨Y, hY⟩ := Quotient.exists_rep F.2
      have hF_eq : toFiniteUnlabeled Y = F := Sigma.ext rfl (heq_of_eq hY)
      rw [← hF_eq]
      change Nat.card (InjHom Y X₀) = 0
      by_contra hpos
      have hne_hom : Nonempty (InjHom Y X₀) := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hpos) |>.1
      obtain ⟨φ⟩ := hne_hom
      have hle_n : F.1 ≤ F₀.1 := by
        have := Fintype.card_le_of_injective φ.1 φ.2
        simpa using this
      have hge_n : F₀.1 ≤ F.1 := hF₀n ▸ hF₁min F hFT
      have heq_n : F.1 = F₀.1 := le_antisymm hle_n hge_n
      have hFTm : F ∈ Tmin := Finset.mem_filter.mpr ⟨hFT, heq_n.trans hF₀n⟩
      have hedge_ge : unlabeledEdgeCount F₀ ≤ unlabeledEdgeCount F := hF₀emin F hFTm
      have hedge_le : unlabeledEdgeCount F ≤ unlabeledEdgeCount F₀ := by
        rw [← hF_eq, ← hF₀_eq, unlabeledEdgeCount_toFiniteUnlabeled,
          unlabeledEdgeCount_toFiniteUnlabeled]
        have hsub : Y.edgeFinset.map (sym2MapEmbedding ⟨φ.1, φ.2⟩) ⊆ X₀.edgeFinset := by
          intro e he
          rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
          induction a using Sym2.ind with
          | _ u v =>
            rw [sym2MapEmbedding_apply, Sym2.map_mk]
            exact SimpleGraph.mem_edgeFinset.mpr (φ.1.map_rel (SimpleGraph.mem_edgeFinset.mp ha))
        exact (Finset.card_map _).symm.le.trans (Finset.card_le_card hsub)
      have hedge_eq : unlabeledEdgeCount F = unlabeledEdgeCount F₀ :=
        le_antisymm hedge_le hedge_ge
      -- Transport `Y` to `Fin F₀.1` and conclude `Y ≃g X₀`, contradicting `F ≠ F₀`.
      let eFin : Fin F.1 ≃ Fin F₀.1 := finCongr heq_n
      let Y' : SimpleGraph (Fin F₀.1) := Y.map eFin.toEmbedding
      have hYY' : Y ≃g Y' := SimpleGraph.Iso.map eFin Y
      let φ' : InjHom Y' X₀ := ⟨φ.1.comp hYY'.symm.toHom, φ.2.comp hYY'.symm.injective⟩
      have hedge' : Y'.edgeFinset.card = X₀.edgeFinset.card := by
        have h1 : unlabeledEdgeCount (toFiniteUnlabeled Y') = unlabeledEdgeCount F := by
          rw [← hF_eq]
          have heqU : toFiniteUnlabeled Y' = toFiniteUnlabeled Y :=
            toFiniteUnlabeled_eq_iff.mpr ⟨hYY'.symm⟩
          rw [heqU]
        have h2 : unlabeledEdgeCount (toFiniteUnlabeled Y') = Y'.edgeFinset.card :=
          unlabeledEdgeCount_toFiniteUnlabeled Y'
        have h3 : unlabeledEdgeCount F₀ = X₀.edgeFinset.card := by
          conv_lhs => rw [← hF₀_eq]
          exact unlabeledEdgeCount_toFiniteUnlabeled X₀
        rw [← h2, h1, hedge_eq, h3]
      obtain ⟨iso⟩ := iso_of_injHom_of_card_eq φ' hedge'
      apply hFne
      rw [← hF_eq, ← hF₀_eq]
      exact toFiniteUnlabeled_eq_iff.mpr ⟨hYY'.trans iso⟩
  rw [Finset.sum_eq_single F₀ hother (fun h => (h hF₀S).elim)] at hsum
  have hpos : 0 < unlabeledInjHomCount F₀ X₀ := by
    unfold unlabeledInjHomCount
    rw [← hX₀]
    change 0 < Nat.card (InjHom X₀ X₀)
    have _ : Nonempty (InjHom X₀ X₀) := ⟨⟨SimpleGraph.Hom.id, Function.injective_id⟩⟩
    exact Nat.card_pos
  have hposR : (unlabeledInjHomCount F₀ X₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact hF₀d ((mul_eq_zero.mp hsum).resolve_right hposR)

/-- **Lovász linear independence of homomorphism counts `#Hom(F → ⋆)`**: if a finite linear
combination `∑ F ∈ ℒ, c F · #Hom(F → X)` vanishes on all finite graphs `X`, then `c F = 0` for
every `F ∈ ℒ`. -/
theorem linear_independent_homCount (ℒ : Finset FiniteUnlabeledGraph)
    (c : FiniteUnlabeledGraph → ℝ)
    (hzero : ∀ (n : ℕ) (X : SimpleGraph (Fin n)),
      ∑ F ∈ ℒ, c F * (unlabeledHomCount F X : ℝ) = 0) :
    ∀ F ∈ ℒ, c F = 0 := by
  classical
  by_contra hall
  push Not at hall
  let T : Finset FiniteUnlabeledGraph := ℒ.filter fun F => c F ≠ 0
  have hTne : T.Nonempty := by
    obtain ⟨F, hFℒ, hFc⟩ := hall
    exact ⟨F, Finset.mem_filter.mpr ⟨hFℒ, hFc⟩⟩
  obtain ⟨F₀, hF₀T, hF₀max⟩ := T.exists_max_image (fun F => F.1) hTne
  have hF₀c : c F₀ ≠ 0 := (Finset.mem_filter.mp hF₀T).2
  -- Choose canonical representatives for each `F ∈ T`.
  let rep (F : FiniteUnlabeledGraph) : SimpleGraph (Fin F.1) := Quotient.out F.2
  have hrep (F : FiniteUnlabeledGraph) : toFiniteUnlabeled (rep F) = F :=
    Sigma.ext rfl (heq_of_eq (Quotient.out_eq F.2))
  let quotSet (F : FiniteUnlabeledGraph) : Finset FiniteUnlabeledGraph :=
    (indepPartitions (rep F)).image fun ρ => finiteGraphClass (quotientGraph (rep F) ρ)
  let S : Finset FiniteUnlabeledGraph := T.biUnion quotSet
  let d (Q : FiniteUnlabeledGraph) : ℝ :=
    ∑ F ∈ T, c F *
      ((((indepPartitions (rep F)).filter
        (fun ρ => finiteGraphClass (quotientGraph (rep F) ρ) = Q)).card : ℕ) : ℝ)
  have hsum_d : ∀ (n : ℕ) (X : SimpleGraph (Fin n)),
      ∑ Q ∈ S, d Q * (unlabeledInjHomCount Q X : ℝ) = 0 := by
    intro n X
    have hTsum : ∑ F ∈ T, c F * (unlabeledHomCount F X : ℝ) = 0 := by
      have h := hzero n X
      rw [← h]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun F hF hFT => ?_
      have hc0 : c F = 0 := by
        by_contra hc
        exact hFT (Finset.mem_filter.mpr ⟨hF, hc⟩)
      rw [hc0, zero_mul]
    rw [← hTsum]
    simp_rw [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F hFT => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← hrep F]
    rw [unlabeledHomCount_toFiniteUnlabeled, card_hom_eq_sum_indepPartition (rep F) X, Nat.cast_sum]
    have hmaps : ∀ ρ ∈ indepPartitions (rep F),
        finiteGraphClass (quotientGraph (rep F) ρ) ∈ S := fun ρ hρ =>
      Finset.mem_biUnion.mpr ⟨F, hFT, Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hconst : ∀ ρ ∈ (indepPartitions (rep F)).filter
        (fun ρ => finiteGraphClass (quotientGraph (rep F) ρ) = Q),
        (Nat.card (InjHom (quotientGraph (rep F) ρ) X) : ℝ) =
          (unlabeledInjHomCount Q X : ℝ) := by
      intro ρ hρ
      rw [← (Finset.mem_filter.mp hρ).2, unlabeledInjHomCount_finiteGraphClass]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- `F₀ ∈ S` (via `ρ = ⊥` on `rep F₀`), so `d F₀ = 0`.
  have hbot_ind : IsIndepPartition (rep F₀) (⊥ : Setoid (Fin F₀.1)) :=
    fun _ _ h huv => huv.ne h
  have hbot_class : finiteGraphClass (quotientGraph (rep F₀) ⊥) = F₀ := by
    conv_rhs => rw [← hrep F₀]
    rw [← finiteGraphClass_fin, finiteGraphClass_eq_iff]
    exact ⟨quotientGraphBotIso (rep F₀)⟩
  have hF₀S : F₀ ∈ S := Finset.mem_biUnion.mpr ⟨F₀, hF₀T, Finset.mem_image.mpr
    ⟨⊥, mem_indepPartitions.mpr hbot_ind, hbot_class⟩⟩
  have hd0 : d F₀ = 0 := linear_independent_injHomCount S d hsum_d F₀ hF₀S
  -- Show `d F₀ = c F₀` because `F₀` has maximum vertex count in `T`.
  have hd_eq : d F₀ = c F₀ := by
    dsimp only [d]
    rw [Finset.sum_eq_single F₀]
    · have hsing : (indepPartitions (rep F₀)).filter
          (fun ρ => finiteGraphClass (quotientGraph (rep F₀) ρ) = F₀) = {⊥} := by
        ext ρ
        simp only [Finset.mem_filter, mem_indepPartitions, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hcls⟩
          have hcard : Nat.card (Quotient ρ) = F₀.1 := by
            have := congrArg Sigma.fst hcls
            simpa only [finiteGraphClass, toFiniteUnlabeled_fst] using this
          have hsurj : Function.Surjective (Quotient.mk ρ) := Quotient.mk_surjective
          have hbij : Function.Bijective (Quotient.mk ρ) := by
            have hcard_eq : Fintype.card (Fin F₀.1) = Fintype.card (Quotient ρ) := by
              rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
            exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩
          ext u v
          change ρ.r u v ↔ u = v
          rw [← Quotient.eq, hbij.1.eq_iff]
        · rintro rfl
          exact ⟨hbot_ind, hbot_class⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one, mul_one]
    · intro F hFT hFne
      have hzero_card : ((indepPartitions (rep F)).filter
          (fun ρ => finiteGraphClass (quotientGraph (rep F) ρ) = F₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ρ hρ
        have hcls := (Finset.mem_filter.mp hρ).2
        have hcard : Nat.card (Quotient ρ) = F₀.1 := by
          have := congrArg Sigma.fst hcls
          simpa only [finiteGraphClass, toFiniteUnlabeled_fst] using this
        have hle1 : F₀.1 ≤ F.1 := by
          rw [← hcard, Nat.card_eq_fintype_card]
          have := Fintype.card_le_of_surjective (Quotient.mk ρ) Quotient.mk_surjective
          simpa using this
        have hle2 : F.1 ≤ F₀.1 := hF₀max F hFT
        have hcard_eq : Fintype.card (Fin F.1) = Fintype.card (Quotient ρ) := by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]; omega
        have hbij : Function.Bijective (Quotient.mk ρ) :=
          (Fintype.bijective_iff_surjective_and_card _).mpr ⟨Quotient.mk_surjective, hcard_eq⟩
        have hρbot : ρ = ⊥ := by
          ext u v; change ρ.r u v ↔ u = v; rw [← Quotient.eq, hbij.1.eq_iff]
        subst hρbot
        apply hFne
        rw [← hcls]
        conv_lhs => rw [← hrep F]
        rw [← finiteGraphClass_fin, finiteGraphClass_eq_iff]
        exact ⟨(quotientGraphBotIso (rep F)).symm⟩
      rw [hzero_card, Nat.cast_zero, mul_zero]
    · intro h; exact (h hF₀T).elim
  exact hF₀c (hd_eq.symm.trans hd0)

end QuotientsAndMobius

/-! ### Main Section 6 Theorems -/

section MainWLTheorems

/-- **Theorem 6.2 (`thm:wl-dimension-graph-motif`, Lanzinger–Barceló / Neuen 2024)**:
Let `Ψ` be a graph motif parameter represented as `Ψ(G) = ∑_{F ∈ ℒ} α_F · #Hom(F → G)` over a
finite collection `ℒ` of pairwise non-isomorphic graphs with nonzero coefficients `α_F ∈ ℝ \ {0}`.
Then the Weisfeiler-Leman dimension of `Ψ` equals `max_{F ∈ ℒ} tw(F)`. -/
theorem wlDim_graphMotif (Ψ : GraphInvariant ℝ) (ℒ : Finset FiniteUnlabeledGraph)
    (α : FiniteUnlabeledGraph → ℝ) (hα : ∀ F ∈ ℒ, α F ≠ 0)
    (hΨ : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      Ψ.eval G = ∑ F ∈ ℒ, α F * (unlabeledHomCount F G : ℝ)) :
    wlDim Ψ = ℒ.sup unlabeledTreewidth := by
  classical
  set t := ℒ.sup unlabeledTreewidth
  -- Upper bound: `IsWLDetermined t Ψ`.
  have hdet : IsWLDetermined t Ψ := by
    intro V W _ _ G H hInd
    rw [hΨ G, hΨ H]
    refine Finset.sum_congr rfl fun F hFℒ => ?_
    congr 1
    rcases F with ⟨n, u⟩
    induction u using Quotient.inductionOn with
    | _ F₀ =>
      have htw : F₀.HasTreewidthLe t := by
        rw [← treewidth_le_iff, ← unlabeledTreewidth_toFiniteUnlabeled]
        exact Finset.le_sup (f := unlabeledTreewidth) hFℒ
      change (unlabeledHomCount (toFiniteUnlabeled F₀) G : ℝ) =
        (unlabeledHomCount (toFiniteUnlabeled F₀) H : ℝ)
      rw [unlabeledHomCount_toFiniteUnlabeled, unlabeledHomCount_toFiniteUnlabeled]
      rw [isHomIndistinguishable_iff] at hInd
      exact congrArg Nat.cast (hInd F₀ htw)
  -- Lower bound: for every `k < t`, `¬IsWLDetermined k Ψ`.
  have hnot : ∀ k < t, ¬IsWLDetermined k Ψ := by
    intro k hkt hdetk
    -- Find `F* ∈ ℒ` with `unlabeledTreewidth F* > k`.
    have hex : ∃ F ∈ ℒ, k < unlabeledTreewidth F := by
      by_contra! hall
      have : t ≤ k := Finset.sup_le hall
      omega
    obtain ⟨Fstar, hFstar_mem, hFstar_tw⟩ := hex
    obtain ⟨F₀, hF₀⟩ := Quotient.exists_rep Fstar.2
    have hFstar_eq : toFiniteUnlabeled F₀ = Fstar := Sigma.ext rfl (heq_of_eq hF₀)
    have hnot_tw : ¬F₀.HasTreewidthLe k := by
      rw [← treewidth_le_iff]
      have : F₀.treewidth = unlabeledTreewidth Fstar := by
        conv_rhs => rw [← hFstar_eq]
        rw [unlabeledTreewidth_toFiniteUnlabeled]
      omega
    -- By homomorphism-distinguishing closure of `HasTreewidthLe k`, pick `(G₀, H₀)` distinguishing
    -- `F₀`.
    have hclosed := isHomDistinguishingClosed_hasTreewidthLe k
    rw [isHomDistinguishingClosed_iff] at hclosed
    obtain ⟨V₀, W₀, _, _, G₀, H₀, hInd₀, hne₀⟩ := hclosed F₀ hnot_tw
    -- For every finite `X`, `G₀ ×g X` and `H₀ ×g X` are `k`-WL-indistinguishable, so `Ψ` agrees.
    let c (F : FiniteUnlabeledGraph) : ℝ :=
      α F * ((unlabeledHomCount F G₀ : ℝ) - (unlabeledHomCount F H₀ : ℝ))
    have hzero : ∀ (n : ℕ) (X : SimpleGraph (Fin n)),
        ∑ F ∈ ℒ, c F * (unlabeledHomCount F X : ℝ) = 0 := by
      intro n X
      have hIndX := isHomIndistinguishable_tensorProd_right hInd₀ X
      have hEq := hdetk (tensorProd G₀ X) (tensorProd H₀ X) hIndX
      rw [hΨ (tensorProd G₀ X), hΨ (tensorProd H₀ X)] at hEq
      have hdiff :
          (∑ F ∈ ℒ, α F * (unlabeledHomCount F (tensorProd G₀ X) : ℝ)) -
          (∑ F ∈ ℒ, α F * (unlabeledHomCount F (tensorProd H₀ X) : ℝ)) = 0 :=
        sub_eq_zero.mpr hEq
      rw [← Finset.sum_sub_distrib] at hdiff
      convert hdiff using 2 with F
      rw [unlabeledHomCount_tensorProd, unlabeledHomCount_tensorProd, Nat.cast_mul, Nat.cast_mul]
      dsimp only [c]
      ring
    have hc0 := linear_independent_homCount ℒ c hzero Fstar hFstar_mem
    have hdiff_ne : (unlabeledHomCount Fstar G₀ : ℝ) - (unlabeledHomCount Fstar H₀ : ℝ) ≠ 0 := by
      rw [sub_ne_zero]
      conv_lhs => rw [← hFstar_eq]
      conv_rhs => rw [← hFstar_eq]
      rw [unlabeledHomCount_toFiniteUnlabeled, unlabeledHomCount_toFiniteUnlabeled]
      exact Nat.cast_injective.ne hne₀
    exact (mul_ne_zero (hα Fstar hFstar_mem) hdiff_ne) hc0
  apply le_antisymm
  · exact wlDim_le_of_isWLDetermined hdet
  · by_contra hlt
    exact hnot (wlDim Ψ) (by omega) (isWLDetermined_wlDim ⟨t, hdet⟩)

/-- Image subgraph of an injective graph homomorphism `φ : InjHom H G`. -/
private def injHomSubgraph {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : InjHom H G) : G.Subgraph where
  verts := Set.range φ.1
  Adj u v := ∃ x y, φ.1 x = u ∧ φ.1 y = v ∧ H.Adj x y
  adj_sub := by rintro u v ⟨x, y, rfl, rfl, hxy⟩; exact φ.1.map_rel hxy
  edge_vert := by rintro u v ⟨x, _, rfl, _, _⟩; exact ⟨x, rfl⟩
  symm := ⟨by rintro u v ⟨x, y, rfl, rfl, hxy⟩; exact ⟨y, x, rfl, rfl, hxy.symm⟩⟩

private noncomputable def injHomSubgraphIso {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : InjHom H G) : H ≃g (injHomSubgraph φ).coe where
  toFun x := ⟨φ.1 x, ⟨x, rfl⟩⟩
  invFun v := v.2.choose
  left_inv x := φ.2 (⟨x, rfl⟩ : ∃ y, φ.1 y = φ.1 x).choose_spec
  right_inv v := Subtype.ext v.2.choose_spec
  map_rel_iff' := by
    intro x y
    change (∃ a b, φ.1 a = φ.1 x ∧ φ.1 b = φ.1 y ∧ H.Adj a b) ↔ H.Adj x y
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      rw [φ.2 ha, φ.2 hb] at hab; exact hab
    · exact fun h => ⟨x, y, rfl, rfl, h⟩

/-- Counting injective homomorphisms equals `|Aut(H)| · #Sub(H → G)`. -/
private theorem card_injHom_eq_card_aut_mul_copyCount {k : ℕ} {V : Type*} [Fintype V]
    (H : SimpleGraph (Fin k)) (G : SimpleGraph V) :
    Nat.card (InjHom H G) = Nat.card (H ≃g H) * G.copyCount H := by
  classical
  have _ : Finite (H ≃g H) := finite_graphIso H H
  let _ : Fintype (InjHom H G) := Fintype.ofFinite _
  let _ : Fintype (H ≃g H) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones,
    copyCount_eq_card_filter,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun φ : InjHom H G => injHomSubgraph φ)
      (t := Finset.univ.filter fun F : G.Subgraph => Nonempty (H ≃g F.coe))
      (fun φ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨injHomSubgraphIso φ⟩⟩)]
  have hfiber : ∀ F ∈ Finset.univ.filter (fun F : G.Subgraph => Nonempty (H ≃g F.coe)),
      (Finset.univ.filter fun φ : InjHom H G => injHomSubgraph φ = F).card =
        Nat.card (H ≃g H) := by
    intro F hF
    obtain ⟨e⟩ := (Finset.mem_filter.mp hF).2
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun φ hφ =>
        have hEq : injHomSubgraph φ = F := (Finset.mem_filter.mp hφ).2
        let iso : H ≃g F.coe := (injHomSubgraphIso φ).trans
          { toFun := fun v => ⟨v.1, hEq ▸ v.2⟩
            invFun := fun v => ⟨v.1, hEq.symm ▸ v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by
              rintro ⟨u, hu⟩ ⟨v, hv⟩
              change F.Adj u v ↔ (injHomSubgraph φ).Adj u v
              rw [hEq] }
        iso.trans e.symm) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro φ₁ hφ₁ φ₂ hφ₂ hIsoEq
      apply Subtype.ext; ext x
      have hx := congrArg (fun σ : H ≃g H => (e (σ x)).1) hIsoEq
      simpa [injHomSubgraphIso] using hx
    · intro σ _
      let φ : InjHom H G :=
        ⟨⟨fun x => (e (σ x)).1, fun hadj => F.adj_sub (e.map_rel_iff.mpr (σ.map_rel_iff.mpr hadj))⟩,
         Subtype.val_injective.comp (e.injective.comp σ.injective)⟩
      have hsubEq : injHomSubgraph φ = F := by
        apply SimpleGraph.Subgraph.ext
        · ext v
          change (∃ x, (e (σ x)).1 = v) ↔ v ∈ F.verts
          constructor
          · rintro ⟨x, rfl⟩; exact (e (σ x)).2
          · intro hv; exact ⟨σ.symm (e.symm ⟨v, hv⟩), by simp⟩
        · funext u v
          apply propext
          change (∃ x y, (e (σ x)).1 = u ∧ (e (σ y)).1 = v ∧ H.Adj x y) ↔ F.Adj u v
          constructor
          · rintro ⟨x, y, rfl, rfl, hxy⟩
            exact e.map_rel_iff.mpr (σ.map_rel_iff.mpr hxy)
          · intro huv
            have hu : u ∈ F.verts := F.edge_vert huv
            have hv : v ∈ F.verts := F.edge_vert huv.symm
            refine ⟨σ.symm (e.symm ⟨u, hu⟩), σ.symm (e.symm ⟨v, hv⟩), by simp, by simp, ?_⟩
            exact σ.symm.map_rel_iff.mpr (e.symm.map_rel_iff.mpr huv)
      refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubEq⟩, ?_⟩
      ext x
      simp [φ, injHomSubgraphIso]
  have hsum : ∑ F ∈ Finset.univ.filter (fun F : G.Subgraph => Nonempty (H ≃g F.coe)),
      ∑ _φ ∈ Finset.univ.filter (fun φ : InjHom H G => injHomSubgraph φ = F), 1 =
      ∑ _F ∈ Finset.univ.filter (fun F : G.Subgraph => Nonempty (H ≃g F.coe)),
        Nat.card (H ≃g H) := by
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [← Finset.card_eq_sum_ones, hfiber F hF]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Lemma 6.3 (`lem:ind-to-hom-basis`, Curticapean–Dell–Marx 2017)**:
For every `k`-vertex graph invariant `Φ` over `ℝ`, there exist a finite collection `ℒ` of pairwise
non-isomorphic graphs and nonzero coefficients `α_F ∈ ℝ \ {0}` such that:
* **(I)** `#IndSub(Φ → G) = ∑_{F ∈ ℒ} α_F · #Hom(F → G)` for all finite graphs `G`;
* **(II)** every `k`-vertex graph `H` with `Φ↓(H) ≠ 0` belongs to `ℒ`;
* **(III)** every `F ∈ ℒ` is a quotient of some `k`-vertex graph `H` with `Φ↓(H) ≠ 0`. -/
theorem indSubCount_hom_basis {k : ℕ} {Φ : GraphInvariant ℝ} (hΦ : Φ.IsKVertex k) :
    ∃ (ℒ : Finset FiniteUnlabeledGraph) (α : FiniteUnlabeledGraph → ℝ),
      (∀ F ∈ ℒ, α F ≠ 0) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        Φ.indSubCount G = ∑ F ∈ ℒ, α F * (unlabeledHomCount F G : ℝ)) ∧
      (∀ H : SimpleGraph (Fin k), Φ.altEnum H ≠ 0 → toFiniteUnlabeled H ∈ ℒ) ∧
      (∀ F ∈ ℒ, ∃ H : SimpleGraph (Fin k), Φ.altEnum H ≠ 0 ∧ IsQuotientUnlabeled F H) := by
  classical
  -- Choose canonical representatives `rep U : SimpleGraph (Fin k)` for each `U : UnlabeledGraph k`.
  let rep (U : UnlabeledGraph k) : SimpleGraph (Fin k) := Quotient.out U
  have hrep (U : UnlabeledGraph k) : Quotient.mk (isoSetoid k) (rep U) = U := Quotient.out_eq U
  -- Universe of all quotients of `k`-vertex graphs with nonzero alternating enumerator.
  let activeU : Finset (UnlabeledGraph k) :=
    Finset.univ.filter fun U => Φ.altEnum (rep U) ≠ 0
  let quotOf (U : UnlabeledGraph k) : Finset FiniteUnlabeledGraph :=
    (indepPartitions (rep U)).image fun ρ => finiteGraphClass (quotientGraph (rep U) ρ)
  let allQ : Finset FiniteUnlabeledGraph := activeU.biUnion quotOf
  let α (F : FiniteUnlabeledGraph) : ℝ :=
    ∑ U ∈ activeU,
      (Φ.altEnum (rep U) / (Nat.card (rep U ≃g rep U) : ℝ)) *
        ∑ ρ ∈ (indepPartitions (rep U)).filter
          (fun ρ => finiteGraphClass (quotientGraph (rep U) ρ) = F),
          (setoidMobius (⊥ : Setoid (Fin k)) ρ : ℝ)
  let ℒ : Finset FiniteUnlabeledGraph := allQ.filter fun F => α F ≠ 0
  refine ⟨ℒ, α, fun F hF => (Finset.mem_filter.mp hF).2, ?_, ?_, ?_⟩
  · -- Part (I): `#IndSub(Φ → G) = ∑_{F ∈ ℒ} α F * #Hom(F → G)`.
    intro V _ G
    rw [indSubCount_eq_sum_altEnum_mul_copyCount hΦ G]
    have hact :
        ∑ U : UnlabeledGraph k,
          Φ.altEnumInvariant.onUnlabeled k U * (unlabeledCopyCount G U : ℝ) =
        ∑ U ∈ activeU,
          (Φ.altEnum (rep U) / (Nat.card (rep U ≃g rep U) : ℝ)) *
            (Nat.card (InjHom (rep U) G) : ℝ) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ activeU)]
      · refine Finset.sum_congr rfl fun U _ => ?_
        have _ : Finite (rep U ≃g rep U) := finite_graphIso _ _
        have haut_pos : 0 < Nat.card (rep U ≃g rep U) := by
          have _ : Nonempty (rep U ≃g rep U) := ⟨SimpleGraph.Iso.refl⟩
          exact Nat.card_pos
        have haut_ne : (Nat.card (rep U ≃g rep U) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr haut_pos.ne'
        conv_rhs => rw [← hrep U]
        rw [GraphInvariant.onUnlabeled_mk, ← GraphInvariant.eval_fin,
          GraphInvariant.altEnumInvariant_eval, unlabeledCopyCount_mk,
          card_injHom_eq_card_aut_mul_copyCount, Nat.cast_mul]
        field_simp [haut_ne]
      · intro U _ hUnot
        have h0 : Φ.altEnum (rep U) = 0 := by
          by_contra hne
          exact hUnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [← hrep U, GraphInvariant.onUnlabeled_mk, ← GraphInvariant.eval_fin,
          GraphInvariant.altEnumInvariant_eval, h0, zero_mul]
    rw [hact]
    have hexpand :
        ∑ U ∈ activeU,
          (Φ.altEnum (rep U) / (Nat.card (rep U ≃g rep U) : ℝ)) *
            (Nat.card (InjHom (rep U) G) : ℝ) =
        ∑ F ∈ allQ, α F * (unlabeledHomCount F G : ℝ) := by
      symm
      simp_rw [α, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U hU => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hmob := congrArg (Int.cast : ℤ → ℝ) (card_injHom_eq_sum_mobius_hom (rep U) G)
      simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hmob
      rw [hmob]
      have hmaps : ∀ ρ ∈ indepPartitions (rep U),
          finiteGraphClass (quotientGraph (rep U) ρ) ∈ allQ := fun ρ hρ =>
        Finset.mem_biUnion.mpr ⟨U, hU, Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [← (Finset.mem_filter.mp hρ).2, unlabeledHomCount_finiteGraphClass]
    rw [hexpand]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun F hF hFnot => ?_
    have h0 : α F = 0 := by
      by_contra hne
      exact hFnot (Finset.mem_filter.mpr ⟨hF, hne⟩)
    rw [h0, zero_mul]
  · -- Part (II): `Φ↓(H) ≠ 0 → toFiniteUnlabeled H ∈ ℒ`.
    intro H hHne
    let U₀ : UnlabeledGraph k := Quotient.mk (isoSetoid k) H
    have hU₀iso : Nonempty (rep U₀ ≃g H) := isoSetoid_mk_eq_iff.mp (hrep U₀)
    obtain ⟨e₀⟩ := hU₀iso
    have hU₀act : U₀ ∈ activeU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [Φ.altEnum_congr e₀]⟩
    have hbot_ind : IsIndepPartition (rep U₀) (⊥ : Setoid (Fin k)) := fun _ _ h huv => huv.ne h
    have hbot_cls : finiteGraphClass (quotientGraph (rep U₀) ⊥) = toFiniteUnlabeled H := by
      rw [← finiteGraphClass_fin, finiteGraphClass_eq_iff]
      exact ⟨(quotientGraphBotIso (rep U₀)).trans e₀⟩
    have hmem_allQ : toFiniteUnlabeled H ∈ allQ :=
      Finset.mem_biUnion.mpr ⟨U₀, hU₀act, Finset.mem_image.mpr
        ⟨⊥, mem_indepPartitions.mpr hbot_ind, hbot_cls⟩⟩
    refine Finset.mem_filter.mpr ⟨hmem_allQ, ?_⟩
    -- Compute `α (toFiniteUnlabeled H) = Φ↓(rep U₀) / |Aut(rep U₀)| ≠ 0`.
    have hα_eq : α (toFiniteUnlabeled H) =
        Φ.altEnum (rep U₀) / (Nat.card (rep U₀ ≃g rep U₀) : ℝ) := by
      dsimp only [α]
      rw [Finset.sum_eq_single U₀]
      · have hsing : (indepPartitions (rep U₀)).filter
            (fun ρ => finiteGraphClass (quotientGraph (rep U₀) ρ) = toFiniteUnlabeled H) = {⊥} := by
          ext ρ
          simp only [Finset.mem_filter, mem_indepPartitions, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hcls⟩
            have hcard : Nat.card (Quotient ρ) = k := by
              have := congrArg Sigma.fst hcls
              simpa only [finiteGraphClass, toFiniteUnlabeled_fst] using this
            have hbij : Function.Bijective (Quotient.mk ρ) :=
              (Fintype.bijective_iff_surjective_and_card _).mpr
                ⟨Quotient.mk_surjective, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
                  hcard]⟩
            ext u v; change ρ.r u v ↔ u = v; rw [← Quotient.eq, hbij.1.eq_iff]
          · rintro rfl; exact ⟨hbot_ind, hbot_cls⟩
        rw [hsing, Finset.sum_singleton, setoidMobius_self, Int.cast_one, mul_one]
      · intro U _ hUne
        have hemp : (indepPartitions (rep U)).filter
            (fun ρ => finiteGraphClass (quotientGraph (rep U) ρ) = toFiniteUnlabeled H) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ρ hρ
          have hcls := (Finset.mem_filter.mp hρ).2
          have hcard : Nat.card (Quotient ρ) = k := by
            have := congrArg Sigma.fst hcls
            simpa only [finiteGraphClass, toFiniteUnlabeled_fst] using this
          have hbij : Function.Bijective (Quotient.mk ρ) :=
            (Fintype.bijective_iff_surjective_and_card _).mpr
              ⟨Quotient.mk_surjective, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
          have hρbot : ρ = ⊥ := by
            ext u v; change ρ.r u v ↔ u = v; rw [← Quotient.eq, hbij.1.eq_iff]
          subst hρbot
          rw [← finiteGraphClass_fin, finiteGraphClass_eq_iff] at hcls
          obtain ⟨e⟩ := hcls
          apply hUne
          rw [← hrep U]
          exact isoSetoid_mk_eq_iff.mpr ⟨(quotientGraphBotIso (rep U)).symm.trans e⟩
        rw [hemp, Finset.sum_empty, mul_zero]
      · intro h; exact (h hU₀act).elim
    rw [hα_eq]
    have _ : Finite (rep U₀ ≃g rep U₀) := finite_graphIso _ _
    have haut_pos : 0 < Nat.card (rep U₀ ≃g rep U₀) := by
      have _ : Nonempty (rep U₀ ≃g rep U₀) := ⟨SimpleGraph.Iso.refl⟩
      exact Nat.card_pos
    exact div_ne_zero (by rwa [Φ.altEnum_congr e₀]) (Nat.cast_ne_zero.mpr haut_pos.ne')
  · -- Part (III): `F ∈ ℒ → ∃ H, Φ↓(H) ≠ 0 ∧ IsQuotientUnlabeled F H`.
    intro F hFℒ
    have hFallQ : F ∈ allQ := (Finset.mem_filter.mp hFℒ).1
    rcases Finset.mem_biUnion.mp hFallQ with ⟨U, hUact, hFq⟩
    rcases Finset.mem_image.mp hFq with ⟨ρ, hρ, rfl⟩
    refine ⟨rep U, (Finset.mem_filter.mp hUact).2, ?_⟩
    obtain ⟨F₀, hF₀eq, ⟨e⟩⟩ := finiteGraphClass_iso (quotientGraph (rep U) ρ)
    exact ⟨F₀, hF₀eq, ρ, mem_indepPartitions.mp hρ, ⟨e.symm⟩⟩

/-- **Lemma 6.4 (`lem:wl-lower-bound-from-alternating-enumerator`)**:
If `Φ` is a `k`-vertex graph invariant over `ℝ` and `H` is a `k`-vertex graph with `Φ↓(H) ≠ 0` and
`tw(H) ≥ ℓ`, then the Weisfeiler-Leman dimension of `#IndSub(Φ → ⋆)` is at least `ℓ`. -/
theorem wlDim_ge_of_altEnum_ne_zero {k ℓ : ℕ} {Φ : GraphInvariant ℝ} (hΦ : Φ.IsKVertex k)
    (H : SimpleGraph (Fin k)) (hHne : Φ.altEnum H ≠ 0) (htw : ℓ ≤ H.treewidth) :
    ℓ ≤ wlDim Φ.indSubInvariant := by
  obtain ⟨ℒ, α, hα, hI, hII, _⟩ := indSubCount_hom_basis hΦ
  have hΨ : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      Φ.indSubInvariant.eval G = ∑ F ∈ ℒ, α F * (unlabeledHomCount F G : ℝ) := by
    intro V _ G
    let _ : Fintype V := Fintype.ofFinite V
    rw [GraphInvariant.indSubInvariant_eval]
    exact hI G
  rw [wlDim_graphMotif Φ.indSubInvariant ℒ α hα hΨ]
  have hmem : toFiniteUnlabeled H ∈ ℒ := hII H hHne
  have hle : unlabeledTreewidth (toFiniteUnlabeled H) ≤ ℒ.sup unlabeledTreewidth :=
    Finset.le_sup (f := unlabeledTreewidth) hmem
  rw [unlabeledTreewidth_toFiniteUnlabeled] at hle
  exact htw.trans hle

/-! ### Complete Bipartite Treewidth, Vertex-Cover Quotient Bound, and Applications -/

/-- `completeGraph (Fin (a + 1))` is a minor of `completeBipartiteGraph a b` whenever `a ≤ b`,
so `a ≤ (completeBipartiteGraph a b).treewidth`. -/
theorem treewidth_completeBipartiteGraph_ge {a b : ℕ} (hab : a ≤ b) :
    a ≤ (completeBipartiteGraph a b).treewidth := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Nat.zero_le _
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  let B : Fin (a + 1) → Set (Fin a ⊕ Fin b) := fun i =>
    if h : i.1 < a - 1 then {Sum.inl ⟨i.1, by omega⟩, Sum.inr ⟨i.1, by omega⟩}
    else if i.1 = a - 1 then {Sum.inl ⟨a - 1, by omega⟩}
    else {Sum.inr ⟨a - 1, by omega⟩}
  have hminor : IsMinor (completeGraph (Fin (a + 1))) (completeBipartiteGraph a b) := by
    refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i
      dsimp only [B]
      split_ifs
      · exact ⟨Sum.inl ⟨i.1, by omega⟩, Set.mem_insert _ _⟩
      · exact Set.singleton_nonempty _
      · exact Set.singleton_nonempty _
    · intro i
      by_cases h1 : i.1 < a - 1
      · have hBi : B i = {Sum.inl ⟨i.1, by omega⟩, Sum.inr ⟨i.1, by omega⟩} := by
          simp [B, h1]
        rw [hBi]
        refine (connected_iff _).mpr ⟨?_, ⟨⟨Sum.inl ⟨i.1, by omega⟩, Set.mem_insert _ _⟩⟩⟩
        have hadj : ((completeBipartiteGraph a b).induce
            ({Sum.inl ⟨i.1, by omega⟩, Sum.inr ⟨i.1, by omega⟩} : Set (Fin a ⊕ Fin b))).Adj
            ⟨Sum.inl ⟨i.1, by omega⟩, Set.mem_insert _ _⟩
            ⟨Sum.inr ⟨i.1, by omega⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ := by
          simp
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Reachable.refl _
        · exact hadj.reachable
        · exact hadj.symm.reachable
        · exact Reachable.refl _
      · by_cases h2 : i.1 = a - 1
        · have hBi : B i = {Sum.inl ⟨a - 1, by omega⟩} := by simp [B, h2]
          rw [hBi]
          exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton,
            ⟨⟨Sum.inl ⟨a - 1, by omega⟩, Set.mem_singleton _⟩⟩⟩
        · have hBi : B i = {Sum.inr ⟨a - 1, by omega⟩} := by simp [B, h1, h2]
          rw [hBi]
          exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton,
            ⟨⟨Sum.inr ⟨a - 1, by omega⟩, Set.mem_singleton _⟩⟩⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      dsimp only [B] at hxi hxj
      split_ifs at hxi with hi1 hi2 <;> split_ifs at hxj with hj1 hj2
      · rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hij (Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h)))
        · exact Sum.inl_ne_inr h
        · exact Sum.inr_ne_inl h
        · exact hij (Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj h)))
      · rcases hxi with rfl | rfl
        · have h := congrArg Fin.val (Sum.inl.inj (Set.mem_singleton_iff.mp hxj))
          simp only at h; omega
        · exact Sum.inr_ne_inl (Set.mem_singleton_iff.mp hxj)
      · rcases hxi with rfl | rfl
        · exact Sum.inl_ne_inr (Set.mem_singleton_iff.mp hxj)
        · have h := congrArg Fin.val (Sum.inr.inj (Set.mem_singleton_iff.mp hxj))
          simp only at h; omega
      · rcases hxj with h | h
        · have h' := congrArg Fin.val (Sum.inl.inj ((Set.mem_singleton_iff.mp hxi).symm.trans h))
          simp only at h'; omega
        · exact Sum.inl_ne_inr ((Set.mem_singleton_iff.mp hxi).symm.trans h)
      · exact hij (Fin.ext (by omega))
      · exact Sum.inl_ne_inr ((Set.mem_singleton_iff.mp hxi).symm.trans
          (Set.mem_singleton_iff.mp hxj))
      · rcases hxj with h | h
        · exact Sum.inr_ne_inl ((Set.mem_singleton_iff.mp hxi).symm.trans h)
        · have h' := congrArg Fin.val (Sum.inr.inj ((Set.mem_singleton_iff.mp hxi).symm.trans h))
          simp only at h'; omega
      · exact Sum.inr_ne_inl ((Set.mem_singleton_iff.mp hxi).symm.trans
          (Set.mem_singleton_iff.mp hxj))
      · exact hij (Fin.ext (by omega))
    · intro i j hij
      dsimp only [B]
      split_ifs with hi1 hi2 hj1 hj2 hj1 hj2 hj1 hj2
      · exact ⟨Sum.inl ⟨i.1, by omega⟩, Set.mem_insert _ _,
          Sum.inr ⟨j.1, by omega⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩
      · exact ⟨Sum.inr ⟨i.1, by omega⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _),
          Sum.inl ⟨a - 1, by omega⟩, Set.mem_singleton _, by simp⟩
      · exact ⟨Sum.inl ⟨i.1, by omega⟩, Set.mem_insert _ _,
          Sum.inr ⟨a - 1, by omega⟩, Set.mem_singleton _, by simp⟩
      · exact ⟨Sum.inl ⟨a - 1, by omega⟩, Set.mem_singleton _,
          Sum.inr ⟨j.1, by omega⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩
      · exact (hij (Fin.ext (by omega))).elim
      · exact ⟨Sum.inl ⟨a - 1, by omega⟩, Set.mem_singleton _,
          Sum.inr ⟨a - 1, by omega⟩, Set.mem_singleton _, by simp⟩
      · exact ⟨Sum.inr ⟨a - 1, by omega⟩, Set.mem_singleton _,
          Sum.inl ⟨j.1, by omega⟩, Set.mem_insert _ _, by simp⟩
      · exact ⟨Sum.inr ⟨a - 1, by omega⟩, Set.mem_singleton _,
          Sum.inl ⟨a - 1, by omega⟩, Set.mem_singleton _, by simp⟩
      · exact (hij (Fin.ext (by omega))).elim
  have htw := hminor.treewidth_le
  rw [treewidth_completeGraph_fin] at htw
  omega

/-- **Section 6 Monotone WL Corollary**: Let `k ≥ 1` and suppose `Φ` is a `k`-vertex graph property
over `ℝ` that is monotone and not `k`-trivial. Then the Weisfeiler-Leman dimension of
`#IndSub(Φ → ⋆)` is strictly greater than `k / 4`. -/
theorem wlDim_monotone_gt_div_four {k : ℕ} (hk : 1 ≤ k) {Φ : GraphInvariant ℝ}
    (hΦ : Φ.IsKVertex k) (hprop : Φ.IsGraphProperty)
    (hmono : Φ.IsMonotonePropOn k) (hnt : ¬Φ.IsKTrivial k) :
    (k : ℝ) / 4 < (wlDim Φ.indSubInvariant : ℝ) := by
  obtain ⟨H, ℓ, hℓ, hHne, hHsub⟩ :=
    alternating_enumerator_monotone_charZero hk Φ hprop hmono hnt
  obtain ⟨f, hf⟩ := hasSubgraphCopy_iff_exists_emb.mp hHsub
  have hminor : IsMinor (completeBipartiteGraph ℓ ℓ) H :=
    IsMinor.of_injective_of_adj f.injective fun u v huv => hf u v huv
  have htw : ℓ ≤ H.treewidth :=
    (treewidth_completeBipartiteGraph_ge le_rfl).trans hminor.treewidth_le
  have hwl : ℓ ≤ wlDim Φ.indSubInvariant := wlDim_ge_of_altEnum_ne_zero hΦ H hHne htw
  have hwlR : (ℓ : ℝ) ≤ (wlDim Φ.indSubInvariant : ℝ) := by exact_mod_cast hwl
  linarith

/-- Folklore bound: for every finite simple graph `F`, `tw(F) ≤ vc(F)`. -/
theorem treewidth_le_vertexCoverNum {V : Type*} [Finite V] (F : SimpleGraph V) :
    F.treewidth ≤ F.vertexCoverNum.toNat := by
  classical
  obtain ⟨C, hCcard, hCvc⟩ := F.vertexCoverNum_exists
  have hCfin : C.Finite := Set.toFinite C
  have hCncard : C.ncard = F.vertexCoverNum.toNat := by
    rw [Set.ncard_def, hCcard]
  let T : SimpleGraph (Option V) := starGraph none
  have hT : T.IsTree := isTree_starGraph none
  let X : Option V → Set V := fun
    | none => C
    | some v => insert v C
  have hTD : F.IsTreeDecompositionOfWidthLe T X F.vertexCoverNum.toNat := by
    refine ⟨⟨hT, ?_, ?_, ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨some v, Set.mem_insert v C⟩
    · intro u v huv
      rcases hCvc huv with hu | hv
      · exact ⟨some v, Set.mem_insert_of_mem v hu, Set.mem_insert v C⟩
      · exact ⟨some u, Set.mem_insert u C, Set.mem_insert_of_mem u hv⟩
    · intro v
      by_cases hv : v ∈ C
      · have hfib : {t : Option V | v ∈ X t} = Set.univ := by
          ext (_ | w) <;> simp [X, hv]
        change (T.induce {t : Option V | v ∈ X t}).Preconnected
        rw [hfib]
        intro a b
        obtain ⟨p⟩ := hT.connected a.1 b.1
        exact ⟨p.induce Set.univ fun _ _ => trivial⟩
      · have hfib : {t : Option V | v ∈ X t} = {some v} := by
          ext (_ | w) <;> simp [X, hv, eq_comm]
        change (T.induce {t : Option V | v ∈ X t}).Preconnected
        rw [hfib]
        exact Preconnected.of_subsingleton
    · rintro (_ | v)
      · exact ⟨hCfin, by simp only [X]; omega⟩
      · exact ⟨hCfin.insert v, (Set.ncard_insert_le v C).trans (by omega)⟩
  exact treewidth_le_iff.mpr (HasTreewidthLe.of_finite hTD)

/-- Contracting an independent-set partition cannot increase the vertex cover number. -/
theorem vertexCoverNum_quotientGraph_le {V : Type*} (H : SimpleGraph V) (ρ : Setoid V) :
    (quotientGraph H ρ).vertexCoverNum ≤ H.vertexCoverNum := by
  obtain ⟨C, hCcard, hCvc⟩ := H.vertexCoverNum_exists
  have hvc' : (quotientGraph H ρ).IsVertexCover (Quotient.mk ρ '' C) := by
    rintro a b ⟨_, u, v, rfl, rfl, huv⟩
    rcases hCvc huv with hu | hv
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  exact hvc'.vertexCoverNum_le.trans ((Set.encard_image_le _ C).trans hCcard.le)

/-- **Lemma 6.6 (`lem:vertex-cover-quotient`)**:
If `F` is a quotient of `H` (`F ⪯ H`), then `tw(F) ≤ vc(F) ≤ vc(H)`. -/
theorem treewidth_le_vertexCoverNum_of_isQuotient {W V : Type*} [Finite W]
    {F : SimpleGraph W} {H : SimpleGraph V} (hq : IsQuotient F H) :
    F.treewidth ≤ F.vertexCoverNum.toNat ∧ F.vertexCoverNum ≤ H.vertexCoverNum := by
  obtain ⟨ρ, _, ⟨e⟩⟩ := hq
  have hvc : F.vertexCoverNum ≤ H.vertexCoverNum := by
    rw [vertexCoverNum_congr e]
    exact vertexCoverNum_quotientGraph_le H ρ
  exact ⟨treewidth_le_vertexCoverNum F, hvc⟩

/-- Every bipartite `k`-vertex graph has vertex cover number at most `⌊k / 2⌋`. -/
theorem vertexCoverNum_le_half_of_isBipartite {k : ℕ} {H : SimpleGraph (Fin k)}
    (hbip : H.IsBipartite) : H.vertexCoverNum.toNat ≤ k / 2 := by
  classical
  obtain ⟨A, B, hAB⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  let Af : Finset (Fin k) := Finset.univ.filter fun v => v ∈ A
  let Bf : Finset (Fin k) := Finset.univ.filter fun v => v ∈ B
  have hdisj : Disjoint Af Bf := Finset.disjoint_left.mpr fun v h1 h2 =>
    Set.disjoint_left.mp hAB.disjoint (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum : Af.card + Bf.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ (Af ∪ Bf)
  have hvcA : H.IsVertexCover A := fun _ _ huv =>
    (hAB.mem_of_adj huv).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hvcB : H.IsVertexCover B := fun _ _ huv =>
    (hAB.mem_of_adj huv).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  have hleA : H.vertexCoverNum.toNat ≤ Af.card := by
    have h1 := hvcA.vertexCoverNum_le
    have hAcoe : (Af : Set (Fin k)) = A := by ext v; simp [Af]
    rw [← hAcoe, Set.encard_coe_eq_coe_finsetCard] at h1
    exact ENat.toNat_le_of_le_natCast h1
  have hleB : H.vertexCoverNum.toNat ≤ Bf.card := by
    have h1 := hvcB.vertexCoverNum_le
    have hBcoe : (Bf : Set (Fin k)) = B := by ext v; simp [Bf]
    rw [← hBcoe, Set.encard_coe_eq_coe_finsetCard] at h1
    exact ENat.toNat_le_of_le_natCast h1
  omega

/-- **Theorem 6.5 (`thm:wl-alleven`)**:
For every `k ≥ 2`, the Weisfeiler-Leman dimension of `#IndSub(Φ_even^{(k)} → ⋆)` is equal to
`⌊k / 2⌋`. -/
theorem wlDim_allEven {k : ℕ} (hk : 2 ≤ k) :
    wlDim ((GraphInvariant.allEvenProp ℝ).slice k).indSubInvariant = k / 2 := by
  classical
  let Φ := (GraphInvariant.allEvenProp ℝ).slice k
  have hΦ : Φ.IsKVertex k := (GraphInvariant.allEvenProp ℝ).slice_isKVertex k
  obtain ⟨ℒ, α, hα, hI, _, hIII⟩ := indSubCount_hom_basis hΦ
  have hΨ : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      Φ.indSubInvariant.eval G = ∑ F ∈ ℒ, α F * (unlabeledHomCount F G : ℝ) := by
    intro V _ G
    let _ : Fintype V := Fintype.ofFinite V
    rw [GraphInvariant.indSubInvariant_eval]
    exact hI G
  apply le_antisymm
  · -- Upper bound: every `F ∈ ℒ` is a quotient of some bipartite `H`, so `tw(F) ≤ vc(H) ≤ k / 2`.
    rw [wlDim_graphMotif Φ.indSubInvariant ℒ α hα hΨ]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨H, hHne, F₀, hF₀eq, hq⟩ := hIII F hF
    rw [GraphInvariant.altEnum_slice_eq _ H (Fintype.card_fin k)] at hHne
    have hbip : H.IsBipartite := (alternating_enumerator_alleven_ne_zero_iff H).mp hHne
    obtain ⟨htw_le, hvc_le⟩ := treewidth_le_vertexCoverNum_of_isQuotient hq
    have hvc_toNat : F₀.vertexCoverNum.toNat ≤ H.vertexCoverNum.toNat :=
      ENat.toNat_le_toNat hvc_le (SimpleGraph.vertexCoverNum_ne_top_of_finite)
    rw [← hF₀eq, unlabeledTreewidth_toFiniteUnlabeled]
    exact (htw_le.trans hvc_toNat).trans (vertexCoverNum_le_half_of_isBipartite hbip)
  · -- Lower bound: `B = K_{⌊k/2⌋, ⌈k/2⌉}` is bipartite with `tw(B) ≥ ⌊k/2⌋` and `Φ↓(B) ≠ 0`.
    let a : ℕ := k / 2
    let b : ℕ := k - a
    have hab : a ≤ b := by dsimp [a, b]; omega
    have hsum : a + b = k := by dsimp [a, b]; omega
    let eVert : Fin a ⊕ Fin b ≃ Fin k := (finSumFinEquiv).trans (finCongr hsum)
    let B : SimpleGraph (Fin k) := (completeBipartiteGraph a b).map eVert.toEmbedding
    have hBiso : completeBipartiteGraph a b ≃g B := SimpleGraph.Iso.map eVert _
    have hB_bip : B.IsBipartite := by
      refine SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
        ⟨eVert '' Set.range Sum.inl, eVert '' Set.range Sum.inr, ?_⟩
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hEq⟩
        exact Sum.inl_ne_inr (eVert.injective hEq).symm
      · rintro u v ⟨_, x, y, hxy, rfl, rfl⟩
        rcases x with x | x <;> rcases y with y | y <;> simp at hxy
        · exact Or.inl ⟨⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩, ⟨Sum.inr y, ⟨y, rfl⟩, rfl⟩⟩
        · exact Or.inr ⟨⟨Sum.inr x, ⟨x, rfl⟩, rfl⟩, ⟨Sum.inl y, ⟨y, rfl⟩, rfl⟩⟩
    have hB_ne : Φ.altEnum B ≠ 0 := by
      rw [GraphInvariant.altEnum_slice_eq _ B (Fintype.card_fin k)]
      exact (alternating_enumerator_alleven_ne_zero_iff B).mpr hB_bip
    have hB_tw : k / 2 ≤ B.treewidth := by
      rw [← hBiso.treewidth_eq]
      exact treewidth_completeBipartiteGraph_ge hab
    exact wlDim_ge_of_altEnum_ne_zero hΦ B hB_ne hB_tw

end MainWLTheorems

end Papers.arxiv_2407_07051
