module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hualin Miao, Xiaoyong Xi, Xiaodong Jia,
   Qingguo Li, Dongsheng Zhao, "Products of two sober dcpo's need not be sober",
   arXiv:2408.08587, https://arxiv.org/abs/2408.08587. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_08587/README.md.
-/

public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.Order.CompletePartialOrder

/-!
# Products of Sober DCPOs: Sufficient Conditions for Countable Open-Set Lattices

This module formalizes Section 3 of `arXiv:2408.08587` ("Products of two sober dcpo's need not be
sober", Hualin Miao, Xiaoyong Xi, Xiaodong Jia, Qingguo Li, and Dongsheng Zhao, `CC0 1.0`).

For countable directed-complete posets `L` and `P` (more generally any countable posets `L` and
`P`, and more generally any countable directed-determined topological spaces `X` and `Y`), the
Scott topology on the product of their open-set lattices coincides with the product of the Scott
topologies, yielding sobriety of each open-set lattice and of their order product.

## Main declarations

- `Papers.arxiv_2408_08587.scottOpensProductEq`: for countable posets `L, P`,
  `Σ(σ(L) × σ(P)) = Σ(σ(L)) × Σ(σ(P))`.
- `Papers.arxiv_2408_08587.scottOpensProdHomeomorph`
- `Papers.arxiv_2408_08587.quasiSober_withScott_opens_of_countable`,
  `Papers.arxiv_2408_08587.soberSpace_withScott_opens_of_countable`: sobriety of `Σ(σ(L))`.
- `Papers.arxiv_2408_08587.quasiSober_withScott_opens_prod_of_countable`,
  `Papers.arxiv_2408_08587.soberSpace_withScott_opens_prod_of_countable`: sobriety of
  `Σ(σ(L) × σ(P))`.
- `Papers.arxiv_2408_08587.scottOpensProductEq_of_isDirectedDetermined`,
  `Papers.arxiv_2408_08587.scottOpensProdHomeomorph_of_isDirectedDetermined`,
  `Papers.arxiv_2408_08587.quasiSober_withScott_opens_of_isDirectedDetermined`,
  `Papers.arxiv_2408_08587.soberSpace_withScott_opens_of_isDirectedDetermined`,
  `Papers.arxiv_2408_08587.quasiSober_withScott_opens_prod_of_isDirectedDetermined`,
  `Papers.arxiv_2408_08587.soberSpace_withScott_opens_prod_of_isDirectedDetermined`:
  generalizations to arbitrary countable directed-determined spaces `X` and `Y`.

## Source correspondence

- `products_of_sober_dcpos.tex` (`arXiv:2408.08587`, Section 3):
  - `Lemma \ref{product}` (L129–L163): `scottOpensProductEq`, `scottOpensProdHomeomorph`
    (generalized from countable dcpos to arbitrary countable posets)
  - `Theorem \ref{sober}` (L164–L169): `quasiSober_withScott_opens_of_countable`,
    `soberSpace_withScott_opens_of_countable`
  - Unlabelled `Theorem` (L170–L175): `quasiSober_withScott_opens_prod_of_countable`,
    `soberSpace_withScott_opens_prod_of_countable`
  - Unlabelled `Remark` (L178–L187):
    `scottOpensProductEq_of_isDirectedDetermined`,
    `scottOpensProdHomeomorph_of_isDirectedDetermined`,
    `quasiSober_withScott_opens_of_isDirectedDetermined`,
    `soberSpace_withScott_opens_of_isDirectedDetermined`,
    `quasiSober_withScott_opens_prod_of_isDirectedDetermined`,
    `soberSpace_withScott_opens_prod_of_isDirectedDetermined`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08587

open Set TopologicalSpace Topology

/-- For any two countable posets (in particular countable dcpos) `L` and `P`, writing
`L* = Opens (WithScott L)` and `P* = Opens (WithScott P)` for the complete lattices of Scott-open
subsets, the Scott topology on the product lattice `L* × P*` coincides with the product of the
Scott topologies on `L*` and `P*`. -/
theorem scottOpensProductEq (L P : Type*) [PartialOrder L] [PartialOrder P]
    [Countable L] [Countable P] :
    Topology.scott (Opens (WithScott L) × Opens (WithScott P)) univ =
      (@instTopologicalSpaceProd (WithScott (Opens (WithScott L)))
        (WithScott (Opens (WithScott P))) _ _) := by
  let _ : Countable (WithScott L) := ‹Countable L›
  let _ : Countable (WithScott P) := ‹Countable P›
  exact Opens.scott_prod_eq_prod_scott_of_countable (X := WithScott L) (Y := WithScott P)

/-- Canonical homeomorphism between `Σ(σ(L) × σ(P))` and `Σ(σ(L)) × Σ(σ(P))` for countable
posets `L` and `P`. -/
def scottOpensProdHomeomorph (L P : Type*) [PartialOrder L] [PartialOrder P]
    [Countable L] [Countable P] :
    WithScott (Opens (WithScott L) × Opens (WithScott P)) ≃ₜ
      WithScott (Opens (WithScott L)) × WithScott (Opens (WithScott P)) :=
  let _ : Countable (WithScott L) := ‹Countable L›
  let _ : Countable (WithScott P) := ‹Countable P›
  Opens.withScottProdHomeomorph (X := WithScott L) (Y := WithScott P)

/-- For any countable poset `L`, the Scott space `Σ(σ(L))` of its Scott-open-set lattice is
quasi-sober. -/
theorem quasiSober_withScott_opens_of_countable (L : Type*) [PartialOrder L] [Countable L] :
    QuasiSober (WithScott (Opens (WithScott L))) := by
  let _ : Countable (WithScott L) := ‹Countable L›
  exact Opens.quasiSober_withScott_of_countable (X := WithScott L)

/-- Every partial order equipped with `Topology.WithScott` is $T_0$, so for a countable poset `L`,
`Σ(σ(L))` is sober (`QuasiSober` and `T0Space`). -/
theorem soberSpace_withScott_opens_of_countable (L : Type*) [PartialOrder L] [Countable L] :
    QuasiSober (WithScott (Opens (WithScott L))) ∧ T0Space (WithScott (Opens (WithScott L))) :=
  ⟨quasiSober_withScott_opens_of_countable L, inferInstance⟩

/-- For any two countable posets `L` and `P`, the Scott space `Σ(σ(L) × σ(P))` of the product of
their Scott-open-set lattices is quasi-sober. -/
theorem quasiSober_withScott_opens_prod_of_countable (L P : Type*) [PartialOrder L] [PartialOrder P]
    [Countable L] [Countable P] :
    QuasiSober (WithScott (Opens (WithScott L) × Opens (WithScott P))) := by
  let _ : Countable (WithScott L) := ‹Countable L›
  let _ : Countable (WithScott P) := ‹Countable P›
  exact Opens.quasiSober_withScott_prod_of_countable (X := WithScott L) (Y := WithScott P)

/-- The Scott space `Σ(σ(L) × σ(P))` is sober (`QuasiSober` and `T0Space`) for any two countable
posets `L` and `P`. -/
theorem soberSpace_withScott_opens_prod_of_countable (L P : Type*) [PartialOrder L] [PartialOrder P]
    [Countable L] [Countable P] :
    QuasiSober (WithScott (Opens (WithScott L) × Opens (WithScott P))) ∧
      T0Space (WithScott (Opens (WithScott L) × Opens (WithScott P))) :=
  ⟨quasiSober_withScott_opens_prod_of_countable L P, inferInstance⟩

/-- For any two countable directed-determined spaces `X` and `Y`,
`Σ(𝒪(X) × 𝒪(Y)) = Σ(𝒪(X)) × Σ(𝒪(Y))`. -/
theorem scottOpensProductEq_of_isDirectedDetermined (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [Countable X] [Countable Y] [IsDirectedDetermined X]
    [IsDirectedDetermined Y] :
    Topology.scott (Opens X × Opens Y) univ =
      (@instTopologicalSpaceProd (WithScott (Opens X)) (WithScott (Opens Y)) _ _) :=
  Opens.scott_prod_eq_prod_scott_of_countable (X := X) (Y := Y)

/-- Canonical homeomorphism `Σ(𝒪(X) × 𝒪(Y)) ≃ₜ Σ(𝒪(X)) × Σ(𝒪(Y))` for countable
directed-determined spaces `X` and `Y`. -/
def scottOpensProdHomeomorph_of_isDirectedDetermined (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [Countable X] [Countable Y] [IsDirectedDetermined X]
    [IsDirectedDetermined Y] :
    WithScott (Opens X × Opens Y) ≃ₜ WithScott (Opens X) × WithScott (Opens Y) :=
  Opens.withScottProdHomeomorph (X := X) (Y := Y)

/-- For any countable directed-determined space `X`, the Scott space `Σ(𝒪(X))` is quasi-sober. -/
theorem quasiSober_withScott_opens_of_isDirectedDetermined (X : Type*) [TopologicalSpace X]
    [Countable X] [IsDirectedDetermined X] :
    QuasiSober (WithScott (Opens X)) :=
  Opens.quasiSober_withScott_of_countable (X := X)

/-- For any countable directed-determined space `X`, the Scott space `Σ(𝒪(X))` is sober
(`QuasiSober` and `T0Space`). -/
theorem soberSpace_withScott_opens_of_isDirectedDetermined (X : Type*) [TopologicalSpace X]
    [Countable X] [IsDirectedDetermined X] :
    QuasiSober (WithScott (Opens X)) ∧ T0Space (WithScott (Opens X)) :=
  ⟨quasiSober_withScott_opens_of_isDirectedDetermined X, inferInstance⟩

/-- For any two countable directed-determined spaces `X` and `Y`, the Scott space
`Σ(𝒪(X) × 𝒪(Y))` is quasi-sober. -/
theorem quasiSober_withScott_opens_prod_of_isDirectedDetermined (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [Countable X] [Countable Y] [IsDirectedDetermined X]
    [IsDirectedDetermined Y] :
    QuasiSober (WithScott (Opens X × Opens Y)) :=
  Opens.quasiSober_withScott_prod_of_countable (X := X) (Y := Y)

/-- For any two countable directed-determined spaces `X` and `Y`, the Scott space
`Σ(𝒪(X) × 𝒪(Y))` is sober (`QuasiSober` and `T0Space`). -/
theorem soberSpace_withScott_opens_prod_of_isDirectedDetermined (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [Countable X] [Countable Y] [IsDirectedDetermined X]
    [IsDirectedDetermined Y] :
    QuasiSober (WithScott (Opens X × Opens Y)) ∧ T0Space (WithScott (Opens X × Opens Y)) :=
  ⟨quasiSober_withScott_opens_prod_of_isDirectedDetermined X Y, inferInstance⟩

end Papers.arxiv_2408_08587
