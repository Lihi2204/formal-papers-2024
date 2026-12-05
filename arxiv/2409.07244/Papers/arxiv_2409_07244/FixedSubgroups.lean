module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cyclic subgroups of GL$(2, q)$",
   arXiv:2409.07244 (v1), https://arxiv.org/abs/2409.07244v1,
   DOI: https://doi.org/10.1080/00927872.2023.2179634.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2409_07244.Diagonalization

import Mathlib.Data.ZMod.Aut
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_2409_07244.CyclicAutomorphisms

/-!
# Conjugacy Orbit Sets and Fixed Diagonal Cyclic Subgroups

This module constructs the subgroup sets and conjugacy orbit quotients used to count conjugacy
classes of reducible cyclic subgroups of $\mathrm{GL}(2, F)$ of order $m$, proves the orbit
bijection $\mathcal{Y} \simeq \mathcal{X}$ when $m \mid |F| - 1$, and characterizes the diagonal
cyclic subgroups fixed by elements of $M(2, F)$ under conjugation:

1. Automorphism exponentiation `powAut g l` for
   $l \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$.
2. Subgroup families `reducibleCyclicSubgroups`, `diagCyclicSubgroups` ($\hat{\mathcal{Y}}$), orbit
   quotients `reducibleCyclicConjClasses` ($\mathcal{X}$) and `diagCyclicMonomialClasses`
   ($\mathcal{Y}$), class count `numReducibleCyclicConjClasses` ($N(m) = |\mathcal{X}|$), and
   fixed-point sets `monomialFixedDiagCyclic` ($\mathrm{Fix}(g)$).
3. The bijection `diagCyclicMonomialClassesEquiv` ($\mathcal{Y} \simeq \mathcal{X}$) and fixed-set
   identities $\mathrm{Fix}(d) = \hat{\mathcal{Y}}$, $\mathrm{Fix}(da) = \mathrm{Fix}(a)$, and
   $\mathrm{Fix}(a) = \{\langle \mathrm{dia}(u, u^l) \rangle \mid o(u) = m,\, l^2 = 1\}$ with
   uniqueness of $l$.

## Main declarations

* `Papers.arxiv_2409_07244.powAut`: exponentiation $g^l$ by an automorphism of
  $\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$.
* `Papers.arxiv_2409_07244.reducibleCyclicSubgroups`,
  `Papers.arxiv_2409_07244.reducibleCyclicConjClasses`,
  `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses`: reducible cyclic subgroups of order
  $m$, their $\mathrm{GL}(2, F)$-conjugacy quotient $\mathcal{X}$, and $N(m) = |\mathcal{X}|$.
* `Papers.arxiv_2409_07244.diagCyclicSubgroups`,
  `Papers.arxiv_2409_07244.diagCyclicMonomialClasses`,
  `Papers.arxiv_2409_07244.monomialFixedDiagCyclic`: diagonal cyclic subgroups $\hat{\mathcal{Y}}$
  of order $m$, $M(2, F)$-orbit quotient $\mathcal{Y}$, and fixed-point set $\mathrm{Fix}(g)$.
* `Papers.arxiv_2409_07244.diagCyclicMonomialClassesEquiv`,
  `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses_eq_card_diagCyclicMonomialClasses`:
  orbit bijection $\mathcal{Y} \simeq \mathcal{X}$ and $N(m) = |\mathcal{Y}|$.
* `Papers.arxiv_2409_07244.monomialFixedDiagCyclic_diag_eq_univ`,
  `Papers.arxiv_2409_07244.monomialFixedDiagCyclic_mul_swapGL_eq`,
  `Papers.arxiv_2409_07244.mem_monomialFixedDiagCyclic_swapGL_iff`,
  `Papers.arxiv_2409_07244.mem_monomialFixedDiagCyclic_mul_swapGL_iff`,
  `Papers.arxiv_2409_07244.zpowers_diag_powAut_eq_iff`,
  `Papers.arxiv_2409_07244.monomialFixedDiagCyclicSwapGLEquiv`: fixed-point structure under $d$,
  $a$, and $da$.

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`), lines 203, 217, 227, and
  350–356: `reducibleCyclicSubgroups`, `reducibleCyclicConjClasses`,
  `numReducibleCyclicConjClasses`, `diagCyclicSubgroups`, `diagCyclicMonomialClasses`,
  `diagCyclicMonomialClassesEquiv`,
  `numReducibleCyclicConjClasses_eq_card_diagCyclicMonomialClasses`.
* `main.tex` (`arXiv:2409.07244v1`), `\label{elmts_of_Fix(da)}`
  (lines 288–312) and line 370: `monomialFixedDiagCyclic`, `monomialFixedDiagCyclic_diag_eq_univ`,
  `monomialFixedDiagCyclic_mul_swapGL_eq`, `mem_monomialFixedDiagCyclic_swapGL_iff`,
  `mem_monomialFixedDiagCyclic_mul_swapGL_iff`, `zpowers_diag_powAut_eq_iff`,
  `monomialFixedDiagCyclicSwapGLEquiv`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_07244

open scoped Pointwise

/-! ### Automorphism exponentiation `powAut` -/

section PowAut

private theorem zmod_zero_unit_val (u : (ZMod 0)ˣ) : (u : ZMod 0).val = 1 :=
  (Nat.coprime_zero_right _).mp (ZMod.val_coe_unit_coprime u)

/-- Exponentiation of a group element $g \in G$ by a multiplicative automorphism
$l \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$, defined via the canonical
natural-number representative of $l(1) \in \mathbb{Z}/m\mathbb{Z}$. -/
def powAut {G : Type*} [Group G] {m : ℕ} (g : G) (l : MulAut (Multiplicative (ZMod m))) : G :=
  g ^ (Multiplicative.toAdd (l (Multiplicative.ofAdd 1))).val

/-- Unfolding characterization of `powAut g l`. -/
theorem powAut_def {G : Type*} [Group G] {m : ℕ} (g : G)
    (l : MulAut (Multiplicative (ZMod m))) :
    powAut g l = g ^ (Multiplicative.toAdd (l (Multiplicative.ofAdd 1))).val := by
  rfl

/-- Any two automorphisms in $\mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$
commute. -/
theorem mulAut_multiplicative_zmod_mul_comm {m : ℕ}
    (l₁ l₂ : MulAut (Multiplicative (ZMod m))) : l₁ * l₂ = l₂ * l₁ :=
  (mulAutZModEquivUnits m).injective <| by rw [map_mul, map_mul, mul_comm]

/-- Raising an $m$-torsion group element $g$ (satisfying $g^m = 1$) to the identity automorphism of
$\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$ returns $g$. -/
@[simp]
theorem powAut_one {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1) :
    powAut g (1 : MulAut (Multiplicative (ZMod m))) = g := by
  rcases m with _ | m
  · rw [powAut_def, ← coe_mulAutZModEquivUnits_apply, zmod_zero_unit_val, pow_one]
  · rcases m with _ | m
    · rw [pow_one] at hg
      rw [hg, powAut_def, one_pow]
    · have : Fact (1 < m + 2) := ⟨by omega⟩
      change g ^ (1 : ZMod (m + 2)).val = g
      rw [ZMod.val_one, pow_one]

/-- Iterated exponentiation of an $m$-torsion element $g$ by automorphisms $l_1$ and $l_2$ equals
exponentiation by their composite $l_2 \cdot l_1$. -/
theorem powAut_powAut {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1)
    (l₁ l₂ : MulAut (Multiplicative (ZMod m))) :
    powAut (powAut g l₁) l₂ = powAut g (l₂ * l₁) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [powAut_def, powAut_def, powAut_def, ← coe_mulAutZModEquivUnits_apply,
      ← coe_mulAutZModEquivUnits_apply, ← coe_mulAutZModEquivUnits_apply,
      zmod_zero_unit_val, zmod_zero_unit_val, zmod_zero_unit_val, pow_one]
  · have : NeZero m := ⟨hm0⟩
    rw [powAut_def, powAut_def, powAut_def, ← pow_mul, ← coe_mulAutZModEquivUnits_apply,
      ← coe_mulAutZModEquivUnits_apply, ← coe_mulAutZModEquivUnits_apply, map_mul, Units.val_mul,
      ZMod.val_mul, mul_comm ((mulAutZModEquivUnits m l₂ : (ZMod m)ˣ) : ZMod m).val]
    have hmod := Nat.div_add_mod
      (((mulAutZModEquivUnits m l₁ : (ZMod m)ˣ) : ZMod m).val *
        ((mulAutZModEquivUnits m l₂ : (ZMod m)ˣ) : ZMod m).val) m
    conv_lhs => rw [← hmod, pow_add, pow_mul, hg, one_pow, one_mul]

/-- Commutative variant of `powAut_powAut`: iterated exponentiation of an $m$-torsion element $g$
by $l_1$ and $l_2$ equals `powAut g (l₁ * l₂)`. -/
theorem powAut_powAut_comm {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1)
    (l₁ l₂ : MulAut (Multiplicative (ZMod m))) :
    powAut (powAut g l₁) l₂ = powAut g (l₁ * l₂) := by
  rw [powAut_powAut hg, mulAut_multiplicative_zmod_mul_comm]

/-- If $g \in G$ has multiplicative order $m$, then `powAut g l` also has multiplicative order $m$
for every $l \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$. -/
theorem orderOf_powAut {G : Type*} [Group G] {m : ℕ} {g : G} (hg : orderOf g = m)
    (l : MulAut (Multiplicative (ZMod m))) : orderOf (powAut g l) = m := by
  rw [powAut_def, ← coe_mulAutZModEquivUnits_apply]
  have hcop : (orderOf g).Coprime ((mulAutZModEquivUnits m l : (ZMod m)ˣ) : ZMod m).val := by
    rw [hg]
    exact (ZMod.val_coe_unit_coprime (mulAutZModEquivUnits m l)).symm
  rw [hcop.orderOf_pow, hg]

/-- For an element $g \in G$ of positive multiplicative order $m$, the map $l \mapsto g^l$ is
injective on $\mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$. -/
theorem powAut_inj {G : Type*} [Group G] {m : ℕ} (hm : 0 < m) {g : G} (hg : orderOf g = m)
    {l₁ l₂ : MulAut (Multiplicative (ZMod m))} :
    powAut g l₁ = powAut g l₂ ↔ l₁ = l₂ := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [powAut_def, powAut_def, pow_inj_mod, hg, ← coe_mulAutZModEquivUnits_apply,
    ← coe_mulAutZModEquivUnits_apply,
    Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
  exact (mulAutZModEquivUnits m).injective (Units.ext (ZMod.val_injective m h))

end PowAut

/-! ### Subgroup families $\mathcal{X}$, $\hat{\mathcal{Y}}$, $\mathcal{Y}$, and actions -/

/-- The set of reducible cyclic subgroups of $\mathrm{GL}(\mathrm{Fin}\,2, F)$ of cardinality
$m$. -/
def reducibleCyclicSubgroups (F : Type*) [Field F] (m : ℕ) : Set (Subgroup (GL (Fin 2) F)) :=
  {H | IsReducibleSubgroup H ∧ IsCyclic H ∧ Nat.card H = m}

/-- Unfolding characterization of `reducibleCyclicSubgroups F m`. -/
theorem reducibleCyclicSubgroups_def (F : Type*) [Field F] (m : ℕ) :
    reducibleCyclicSubgroups F m = {H | IsReducibleSubgroup H ∧ IsCyclic H ∧ Nat.card H = m} := by
  rfl

/-- Membership in `reducibleCyclicSubgroups F m` holds iff $H$ is reducible, cyclic, and of
cardinality $m$. -/
@[simp]
theorem mem_reducibleCyclicSubgroups_iff {F : Type*} [Field F] {m : ℕ}
    {H : Subgroup (GL (Fin 2) F)} :
    H ∈ reducibleCyclicSubgroups F m ↔
      IsReducibleSubgroup H ∧ IsCyclic H ∧ Nat.card H = m := by
  rfl

/-- For $m > 0$, $H$ lies in `reducibleCyclicSubgroups F m` iff $H$ is reducible and
multiplicatively isomorphic to $\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$. -/
theorem mem_reducibleCyclicSubgroups_iff_mulEquiv {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {H : Subgroup (GL (Fin 2) F)} :
    H ∈ reducibleCyclicSubgroups F m ↔
      IsReducibleSubgroup H ∧ Nonempty (H ≃* Multiplicative (ZMod m)) := by
  rw [mem_reducibleCyclicSubgroups_iff, nonempty_mulEquiv_multiplicative_zmod_iff hm]

/-- Conjugation action of $\mathrm{GL}(\mathrm{Fin}\,2, F)$ on `reducibleCyclicSubgroups F m`. -/
instance instMulActionConjGLReducibleCyclic (F : Type*) [Field F] (m : ℕ) :
    MulAction (ConjAct (GL (Fin 2) F)) (reducibleCyclicSubgroups F m) where
  smul c H :=
    ⟨c • H.1, by
      have : IsCyclic H.1 := H.2.2.1
      let e := Subgroup.equivSMul c H.1
      refine ⟨?_, isCyclic_of_surjective e e.surjective, ?_⟩
      · rw [← ConjAct.toConjAct_ofConjAct c, isReducibleSubgroup_conj_iff]
        exact H.2.1
      · rw [← Nat.card_congr e.toEquiv, H.2.2.2]⟩
  one_smul H := Subtype.ext (one_smul _ H.1)
  mul_smul c₁ c₂ H := Subtype.ext (mul_smul c₁ c₂ H.1)

/-- Coercion to `Subgroup (GL (Fin 2) F)` commutes with the conjugation action on
`reducibleCyclicSubgroups F m`. -/
@[simp]
theorem coe_smul_reducibleCyclicSubgroups {F : Type*} [Field F] {m : ℕ}
    (c : ConjAct (GL (Fin 2) F)) (H : reducibleCyclicSubgroups F m) :
    ((c • H : reducibleCyclicSubgroups F m) : Subgroup (GL (Fin 2) F)) =
      c • (H : Subgroup (GL (Fin 2) F)) := by
  rfl

/-- The orbit quotient $\mathcal{X}$ of $\mathrm{GL}(\mathrm{Fin}\,2, F)$-conjugacy classes of
reducible cyclic subgroups of order $m$. -/
@[expose]
def reducibleCyclicConjClasses (F : Type*) [Field F] (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct (GL (Fin 2) F)) (reducibleCyclicSubgroups F m)

/-- The number $N(m) = |\mathcal{X}|$ of $\mathrm{GL}(\mathrm{Fin}\,2, F)$-conjugacy classes of
reducible cyclic subgroups of order $m$. -/
noncomputable def numReducibleCyclicConjClasses (F : Type*) [Field F] (m : ℕ) : ℕ :=
  Nat.card (reducibleCyclicConjClasses F m)

/-- Unfolding characterization of `numReducibleCyclicConjClasses F m`. -/
theorem numReducibleCyclicConjClasses_def (F : Type*) [Field F] (m : ℕ) :
    numReducibleCyclicConjClasses F m = Nat.card (reducibleCyclicConjClasses F m) := by
  rfl

/-- The set $\hat{\mathcal{Y}}$ of cyclic subgroups of $D(2, F)$ of cardinality $m$. -/
def diagCyclicSubgroups (F : Type*) [Field F] (m : ℕ) : Set (Subgroup (GL (Fin 2) F)) :=
  {H | H ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic H ∧ Nat.card H = m}

/-- Unfolding characterization of `diagCyclicSubgroups F m`. -/
theorem diagCyclicSubgroups_def (F : Type*) [Field F] (m : ℕ) :
    diagCyclicSubgroups F m =
      {H | H ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic H ∧ Nat.card H = m} := by
  rfl

/-- Membership in `diagCyclicSubgroups F m` holds iff $H \le D(2, F)$, $H$ is cyclic, and
$|H| = m$. -/
@[simp]
theorem mem_diagCyclicSubgroups_iff {F : Type*} [Field F] {m : ℕ}
    {H : Subgroup (GL (Fin 2) F)} :
    H ∈ diagCyclicSubgroups F m ↔
      H ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic H ∧ Nat.card H = m := by
  rfl

/-- For $m > 0$, $H$ lies in `diagCyclicSubgroups F m` iff $H \le D(2, F)$ and $H$ is
multiplicatively isomorphic to $\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$. -/
theorem mem_diagCyclicSubgroups_iff_mulEquiv {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {H : Subgroup (GL (Fin 2) F)} :
    H ∈ diagCyclicSubgroups F m ↔
      H ≤ TauCeti.diagonalTorus F 2 ∧ Nonempty (H ≃* Multiplicative (ZMod m)) := by
  rw [mem_diagCyclicSubgroups_iff, nonempty_mulEquiv_multiplicative_zmod_iff hm]

/-- Conjugation action of the monomial subgroup $M(2, F)$ on `diagCyclicSubgroups F m`. -/
instance instMulActionMonomialDiagCyclic (F : Type*) [Field F] (m : ℕ) :
    MulAction (monomialSubgroup F) (diagCyclicSubgroups F m) where
  smul g H :=
    ⟨ConjAct.toConjAct (g : GL (Fin 2) F) • H.1, by
      have : IsCyclic H.1 := H.2.2.1
      let e := Subgroup.equivSMul (ConjAct.toConjAct (g : GL (Fin 2) F)) H.1
      refine ⟨?_, isCyclic_of_surjective e e.surjective, ?_⟩
      · intro x hx
        rw [Subgroup.mem_smul_pointwise_iff_exists] at hx
        obtain ⟨h, hhH, rfl⟩ := hx
        exact conj_mem_diagonalTorus_of_mem_monomialSubgroup g.2 (H.2.1 hhH)
      · rw [← Nat.card_congr e.toEquiv, H.2.2.2]⟩
  one_smul H := Subtype.ext <| by
    change ConjAct.toConjAct (1 : GL (Fin 2) F) • H.1 = H.1
    rw [map_one, one_smul]
  mul_smul g₁ g₂ H := Subtype.ext <| by
    change ConjAct.toConjAct ((g₁ : GL (Fin 2) F) * g₂) • H.1 =
      ConjAct.toConjAct (g₁ : GL (Fin 2) F) • (ConjAct.toConjAct (g₂ : GL (Fin 2) F) • H.1)
    rw [map_mul, mul_smul]

/-- Coercion to `Subgroup (GL (Fin 2) F)` commutes with the conjugation action of $M(2, F)$ on
`diagCyclicSubgroups F m`. -/
@[simp]
theorem coe_smul_diagCyclicSubgroups {F : Type*} [Field F] {m : ℕ}
    (g : monomialSubgroup F) (H : diagCyclicSubgroups F m) :
    ((g • H : diagCyclicSubgroups F m) : Subgroup (GL (Fin 2) F)) =
      ConjAct.toConjAct (g : GL (Fin 2) F) • (H : Subgroup (GL (Fin 2) F)) := by
  rfl

/-- The orbit quotient $\mathcal{Y}$ of $M(2, F)$-conjugacy classes of diagonal cyclic subgroups of
order $m$. -/
@[expose]
def diagCyclicMonomialClasses (F : Type*) [Field F] (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (monomialSubgroup F) (diagCyclicSubgroups F m)

/-- The fixed-point set $\mathrm{Fix}(g) \subseteq \hat{\mathcal{Y}}$ of diagonal cyclic subgroups
of order $m$ fixed by $g \in M(2, F)$ under conjugation. -/
def monomialFixedDiagCyclic (F : Type*) [Field F] (m : ℕ) (g : monomialSubgroup F) :
    Set (diagCyclicSubgroups F m) :=
  MulAction.fixedBy (diagCyclicSubgroups F m) g

/-- Unfolding characterization of `monomialFixedDiagCyclic F m g`. -/
theorem monomialFixedDiagCyclic_def (F : Type*) [Field F] (m : ℕ) (g : monomialSubgroup F) :
    monomialFixedDiagCyclic F m g = MulAction.fixedBy (diagCyclicSubgroups F m) g := by
  rfl

/-- A diagonal cyclic subgroup $H \in \hat{\mathcal{Y}}$ belongs to $\mathrm{Fix}(g)$ iff
$g H g^{-1} = H$ in $\mathrm{GL}(\mathrm{Fin}\,2, F)$. -/
@[simp]
theorem mem_monomialFixedDiagCyclic_iff {F : Type*} [Field F] {m : ℕ} {g : monomialSubgroup F}
    {H : diagCyclicSubgroups F m} :
    H ∈ monomialFixedDiagCyclic F m g ↔
      ConjAct.toConjAct (g : GL (Fin 2) F) • (H : Subgroup (GL (Fin 2) F)) =
        (H : Subgroup (GL (Fin 2) F)) := by
  exact Subtype.ext_iff

/-! ### Orbit bijection $\mathcal{Y} \simeq \mathcal{X}$ -/

/-- Canonical inclusion of `diagCyclicSubgroups F m` into `reducibleCyclicSubgroups F m`, since
every subgroup of $D(2, F)$ is reducible. -/
def diagToReducibleCyclic {F : Type*} [Field F] {m : ℕ}
    (H : diagCyclicSubgroups F m) : reducibleCyclicSubgroups F m :=
  ⟨H.1, isReducibleSubgroup_of_le_diagonalTorus H.2.1, H.2.2.1, H.2.2.2⟩

/-- Coercion of `diagToReducibleCyclic H` to `Subgroup (GL (Fin 2) F)`. -/
@[simp]
theorem coe_diagToReducibleCyclic {F : Type*} [Field F] {m : ℕ} (H : diagCyclicSubgroups F m) :
    (diagToReducibleCyclic H : Subgroup (GL (Fin 2) F)) = H := by
  rfl

private theorem cast_ne_zero_of_dvd_card_sub_one {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) : (m : F) ≠ 0 := by
  classical
  cases nonempty_fintype F
  obtain ⟨k, hk⟩ := hm
  have hpos : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hF : Nat.card F = m * k + 1 := by omega
  intro hm0
  have hcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  rw [hF, Nat.cast_add, Nat.cast_mul, hm0, zero_mul, zero_add, Nat.cast_one] at hcast
  exact one_ne_zero hcast

/-- Over a finite field $F$, when $m$ divides $|F| - 1$, inclusion of $D(2, F)$ into
$\mathrm{GL}(\mathrm{Fin}\,2, F)$ induces a bijection $\mathcal{Y} \simeq \mathcal{X}$ between
$M(2, F)$-conjugacy classes of diagonal cyclic subgroups of order $m$ and
$\mathrm{GL}(\mathrm{Fin}\,2, F)$-conjugacy classes of reducible cyclic subgroups of order $m$. -/
noncomputable def diagCyclicMonomialClassesEquiv {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    diagCyclicMonomialClasses F m ≃ reducibleCyclicConjClasses F m := by
  let f : diagCyclicMonomialClasses F m → reducibleCyclicConjClasses F m :=
    Quotient.lift (fun H ↦ (⟦diagToReducibleCyclic H⟧ : reducibleCyclicConjClasses F m))
      (fun H₁ H₂ ⟨g, hg⟩ ↦ by
        have hg_val : ConjAct.toConjAct (g : GL (Fin 2) F) • H₂.1 = H₁.1 :=
          congrArg Subtype.val (hg : g • H₂ = H₁)
        exact Quotient.sound ⟨ConjAct.toConjAct (g : GL (Fin 2) F), Subtype.ext hg_val⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h H₁ => ?_
    induction q₂ using Quotient.inductionOn with | h H₂ => ?_
    obtain ⟨c, hc⟩ := Quotient.exact hq
    have hconj : ConjAct.toConjAct (ConjAct.ofConjAct c) • H₂.1 = H₁.1 := by
      simpa using congrArg Subtype.val
        (hc : c • diagToReducibleCyclic H₂ = diagToReducibleCyclic H₁)
    by_cases h_eq : H₂.1 = H₁.1
    · exact congrArg Quotient.mk'' (Subtype.ext h_eq.symm)
    · exact Quotient.sound
        ⟨⟨ConjAct.ofConjAct c, mem_monomialSubgroup_of_conj_eq H₂.2.1 H₁.2.1 h_eq hconj⟩,
          Subtype.ext hconj⟩
  · intro q
    induction q using Quotient.inductionOn with | h K => ?_
    have hm_pos : 0 < m := pos_of_dvd_card_sub_one hm
    have hfinK : Finite K.1 := Nat.finite_of_card_ne_zero (by rw [K.2.2.2]; exact hm_pos.ne')
    have hcard_ne : (Nat.card K.1 : F) ≠ 0 := by
      rw [K.2.2.2]
      exact cast_ne_zero_of_dvd_card_sub_one hm
    obtain ⟨g, hg_diag⟩ := exists_conj_le_diagonalTorus_of_card_ne_zero hcard_ne K.2.1
    have : IsCyclic K.1 := K.2.2.1
    let e := Subgroup.equivSMul (ConjAct.toConjAct g) K.1
    let H : diagCyclicSubgroups F m :=
      ⟨ConjAct.toConjAct g • K.1, hg_diag, isCyclic_of_surjective e e.surjective, by
        rw [← Nat.card_congr e.toEquiv, K.2.2.2]⟩
    exact ⟨⟦H⟧, Quotient.sound ⟨ConjAct.toConjAct g, Subtype.ext rfl⟩⟩

/-- Under `diagCyclicMonomialClassesEquiv`, the $M(2, F)$-orbit of $H \in \hat{\mathcal{Y}}$ maps to
the $\mathrm{GL}(\mathrm{Fin}\,2, F)$-orbit of `diagToReducibleCyclic H`. -/
@[simp]
theorem diagCyclicMonomialClassesEquiv_mk {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) (H : diagCyclicSubgroups F m) :
    diagCyclicMonomialClassesEquiv hm ⟦H⟧ = ⟦diagToReducibleCyclic H⟧ := by
  rfl

/-- Over a finite field $F$, when $m$ divides $|F| - 1$, the number $N(m)$ of
$\mathrm{GL}(\mathrm{Fin}\,2, F)$-conjugacy classes of reducible cyclic subgroups of order $m$
equals the number of $M(2, F)$-orbits on $\hat{\mathcal{Y}}$. -/
theorem numReducibleCyclicConjClasses_eq_card_diagCyclicMonomialClasses
    {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : m ∣ Nat.card F - 1) :
    numReducibleCyclicConjClasses F m = Nat.card (diagCyclicMonomialClasses F m) := by
  rw [numReducibleCyclicConjClasses_def]
  exact Nat.card_congr (diagCyclicMonomialClassesEquiv hm).symm

/-! ### Fixed-point sets $\mathrm{Fix}(d)$ and $\mathrm{Fix}(da)$ -/

/-- Conjugation of a cyclic subgroup $\langle x \rangle$ by $g$ equals
$\langle g x g^{-1} \rangle$. -/
theorem conjAct_smul_zpowers {G : Type*} [Group G] (g x : G) :
    ConjAct.toConjAct g • Subgroup.zpowers x = Subgroup.zpowers (g * x * g⁻¹) := by
  refine le_antisymm (fun y hy ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · rw [Subgroup.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    refine ⟨n, ?_⟩
    change (g * x * g⁻¹) ^ n = ConjAct.toConjAct g • (x ^ n)
    rw [ConjAct.toConjAct_smul, ← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
  · exact Subgroup.smul_mem_pointwise_smul x (ConjAct.toConjAct g) (Subgroup.zpowers x)
      (Subgroup.mem_zpowers x)

section FixedPointGeneral

variable {F : Type*} [Field F] {m : ℕ}

/-- Every diagonal matrix $d \in D(2, F)$ fixes every diagonal cyclic subgroup in
$\hat{\mathcal{Y}}$ under conjugation. -/
theorem monomialFixedDiagCyclic_diag_eq_univ {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) :
    monomialFixedDiagCyclic F m ⟨d, diagonalTorus_le_monomialSubgroup F hd⟩ = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun H ↦ ?_
  rw [mem_monomialFixedDiagCyclic_iff]
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  have hcomm : ∀ y ∈ H.1, ConjAct.toConjAct d • y = y := fun y hy ↦ by
    have hdy : d * y = y * d :=
      congrArg Subtype.val
        (IsMulCommutative.is_comm.comm (⟨d, hd⟩ : TauCeti.diagonalTorus F 2) ⟨y, H.2.1 hy⟩)
    rw [ConjAct.toConjAct_smul, hdy, mul_inv_cancel_right]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hcomm y hy).symm ▸ hy, fun hx ↦ ⟨x, hx, hcomm x hx⟩⟩

/-- For every diagonal matrix $d \in D(2, F)$, the fixed-point set $\mathrm{Fix}(da)$ coincides with
$\mathrm{Fix}(a)$. -/
theorem monomialFixedDiagCyclic_mul_swapGL_eq {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) :
    monomialFixedDiagCyclic F m
      ⟨d * swapGL F,
        (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
          (swapGL_mem_monomialSubgroup F)⟩ =
      monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩ := by
  let gd : monomialSubgroup F := ⟨d, diagonalTorus_le_monomialSubgroup F hd⟩
  let ga : monomialSubgroup F := ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩
  have hgd_fix : ∀ K : diagCyclicSubgroups F m, gd • K = K := fun K ↦ by
    change K ∈ monomialFixedDiagCyclic F m gd
    rw [monomialFixedDiagCyclic_diag_eq_univ hd]
    exact Set.mem_univ K
  ext H
  change (gd * ga) • H = H ↔ ga • H = H
  rw [mul_smul, hgd_fix (ga • H)]

/-- For any unit $u \in F^\times$ of order $m$ and any automorphism
$l \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$, the cyclic subgroup
$\langle \mathrm{dia}(u, u^l) \rangle$ belongs to `diagCyclicSubgroups F m`. -/
theorem zpowers_diag_powAut_mem_diagCyclicSubgroups {u : Fˣ} (hu : orderOf u = m)
    (l : MulAut (Multiplicative (ZMod m))) :
    Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) ∈ diagCyclicSubgroups F m := by
  refine ⟨Subgroup.zpowers_le.mpr (diagGL_pair_mem_diagonalTorus u (powAut u l)),
    inferInstance, ?_⟩
  rw [Nat.card_zpowers, orderOf_diagGL_pair, orderOf_powAut hu l, hu, Nat.lcm_self]

private theorem conj_swapGL_zpowers_diag_powAut_eq {u : Fˣ} (hu : orderOf u = m)
    {l : MulAut (Multiplicative (ZMod m))} (hl : l ^ 2 = 1) :
    ConjAct.toConjAct (swapGL F) • Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) =
      Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) := by
  have hum : u ^ m = 1 := hu ▸ pow_orderOf_eq_one u
  have hle : ConjAct.toConjAct (swapGL F) •
      Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) ≤
      Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) := by
    rw [conjAct_smul_zpowers, swapGL_mul_diagGL_pair_mul_swapGL_inv, Subgroup.zpowers_le]
    have hmem :
        TauCeti.diagGL ![u, powAut u l] ^
            (Multiplicative.toAdd (l (Multiplicative.ofAdd 1))).val ∈
          Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) :=
      (Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l])).pow_mem
        (Subgroup.mem_zpowers (TauCeti.diagGL ![u, powAut u l])) _
    rwa [diagGL_pair_pow, ← powAut_def, ← powAut_def, powAut_powAut hum, ← sq, hl,
      powAut_one hum] at hmem
  refine le_antisymm hle ?_
  have hle' := Subgroup.pointwise_smul_le_pointwise_smul_iff
    (a := ConjAct.toConjAct (swapGL F)).mpr hle
  rwa [← mul_smul, ← map_mul, swapGL_mul_self, map_one, one_smul] at hle'

end FixedPointGeneral

section FixedPointFiniteField

variable {F : Type*} [Field F] [Finite F] {m : ℕ}

private theorem zpowers_diag_powAut_le_of_orderOf_eq {u₁ u₂ : Fˣ} (hu₁ : orderOf u₁ = m)
    (hu₂ : orderOf u₂ = m) (l : MulAut (Multiplicative (ZMod m))) :
    Subgroup.zpowers (TauCeti.diagGL ![u₁, powAut u₁ l]) ≤
      Subgroup.zpowers (TauCeti.diagGL ![u₂, powAut u₂ l]) := by
  rw [Subgroup.zpowers_le]
  have hu_mem : u₁ ∈ Subgroup.zpowers u₂ :=
    zpowers_eq_of_orderOf_eq (hu₁.trans hu₂.symm) ▸ Subgroup.mem_zpowers u₁
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
  refine ⟨z, ?_⟩
  change TauCeti.diagGL ![u₂, powAut u₂ l] ^ z =
    TauCeti.diagGL ![u₂ ^ z, powAut (u₂ ^ z) l]
  rw [diagGL_pair_zpow, powAut_def, powAut_def]
  congr 1
  have hzpow : (u₂ ^ (Multiplicative.toAdd (l (Multiplicative.ofAdd 1))).val) ^ z =
      (u₂ ^ z) ^ (Multiplicative.toAdd (l (Multiplicative.ofAdd 1))).val := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  rw [hzpow]

/-- Over a finite field $F$, for any units $u_1, u_2 \in F^\times$ of multiplicative order $m$ and
any automorphisms $l_1, l_2 \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$,
the cyclic subgroups $\langle \mathrm{dia}(u_1, u_1^{l_1}) \rangle$ and
$\langle \mathrm{dia}(u_2, u_2^{l_2}) \rangle$ coincide if and only if $l_1 = l_2$. -/
theorem zpowers_diag_powAut_eq_iff {u₁ u₂ : Fˣ} {l₁ l₂ : MulAut (Multiplicative (ZMod m))}
    (hu₁ : orderOf u₁ = m) (hu₂ : orderOf u₂ = m) :
    Subgroup.zpowers (TauCeti.diagGL ![u₁, powAut u₁ l₁]) =
      Subgroup.zpowers (TauCeti.diagGL ![u₂, powAut u₂ l₂]) ↔ l₁ = l₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_antisymm
    (zpowers_diag_powAut_le_of_orderOf_eq hu₁ hu₂ l₁)
    (zpowers_diag_powAut_le_of_orderOf_eq hu₂ hu₁ l₁)⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (h ▸ Subgroup.mem_zpowers _)
  rw [diagGL_pair_zpow] at hz
  obtain ⟨hu_eq, hpow_eq⟩ := diagGL_pair_inj.mp hz.symm
  have hpow₂ : (powAut u₂ l₂) ^ z = powAut u₁ l₂ := by
    rw [hu_eq, powAut_def, powAut_def, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul]
  rw [hpow₂] at hpow_eq
  have hm_pos : 0 < m := by
    classical
    cases nonempty_fintype F
    exact hu₁ ▸ (isOfFinOrder_of_finite u₁).orderOf_pos
  exact (powAut_inj hm_pos hu₁).mp hpow_eq

/-- Over a finite field $F$, a diagonal cyclic subgroup $H \in \hat{\mathcal{Y}}$ of order $m$ is
fixed by the swap matrix $a$ under conjugation if and only if
$H = \langle \mathrm{dia}(u, u^l) \rangle$ for some unit $u \in F^\times$ of order $m$ and some
automorphism $l \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$ satisfying
$l^2 = 1$. -/
theorem mem_monomialFixedDiagCyclic_swapGL_iff (H : diagCyclicSubgroups F m) :
    H ∈ monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩ ↔
      ∃ u : Fˣ, orderOf u = m ∧
        ∃ l : MulAut (Multiplicative (ZMod m)), l ^ 2 = 1 ∧
          (H : Subgroup (GL (Fin 2) F)) =
            Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) := by
  rw [mem_monomialFixedDiagCyclic_iff]
  refine ⟨fun hfix ↦ ?_, fun ⟨u, hu, l, hl, hH⟩ ↦ hH ▸ conj_swapGL_zpowers_diag_powAut_eq hu hl⟩
  have hfin_diag : Finite (TauCeti.diagonalTorus F 2) :=
    Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
  have hfin_H : Finite H.1 := Finite.of_equiv _ (H.1.subgroupOfEquivOfLe H.2.1).toEquiv
  have hm_pos : 0 < m := H.2.2.2 ▸ @Nat.card_pos H.1 ⟨1⟩ hfin_H
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨g₀, hg₀_gen⟩ := H.2.2.1.exists_generator
  have hH_eq : H.1 = Subgroup.zpowers g₀.1 := by
    refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr g₀.2)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_gen ⟨x, hx⟩)
    exact ⟨z, congrArg Subtype.val hz⟩
  have hord_g₀ : orderOf g₀.1 = m := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg₀_gen, H.2.2.2]
  obtain ⟨u, u', hg₀_diag⟩ := mem_diagonalTorus_two_iff_exists_diagGL.mp (H.2.1 g₀.2)
  rw [hg₀_diag] at hH_eq hord_g₀
  have hfin_d : IsOfFinOrder (TauCeti.diagGL ![u, u']) := orderOf_pos_iff.mp (hord_g₀ ▸ hm_pos)
  have hswap_zpow :
      Subgroup.zpowers (TauCeti.diagGL ![u', u]) = Subgroup.zpowers (TauCeti.diagGL ![u, u']) := by
    simpa [hH_eq, conjAct_smul_zpowers, swapGL_mul_diagGL_pair_mul_swapGL_inv] using hfix
  have hmem : TauCeti.diagGL ![u', u] ∈ Subgroup.zpowers (TauCeti.diagGL ![u, u']) :=
    hswap_zpow ▸ Subgroup.mem_zpowers _
  rw [← hfin_d.mem_powers_iff_mem_zpowers] at hmem
  obtain ⟨k, hk⟩ := hmem
  change TauCeti.diagGL ![u, u'] ^ k = TauCeti.diagGL ![u', u] at hk
  rw [diagGL_pair_pow] at hk
  obtain ⟨hu'_eq, hu_eq⟩ := diagGL_pair_inj.mp hk.symm
  have hord_eq : orderOf u = orderOf u' :=
    Nat.dvd_antisymm (hu_eq ▸ orderOf_pow_dvd k) (hu'_eq ▸ orderOf_pow_dvd k)
  have hu_ord : orderOf u = m := by
    rw [orderOf_diagGL_pair, ← hord_eq, Nat.lcm_self] at hord_g₀
    exact hord_g₀
  have hkk_pow : u ^ (k * k) = u ^ 1 := by
    rw [pow_one, pow_mul, ← hu'_eq, ← hu_eq]
  have hkk_mod : k * k ≡ 1 [MOD m] := by
    rwa [pow_inj_mod, hu_ord] at hkk_pow
  have hkk_zmod : (k : ZMod m) * (k : ZMod m) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_eq_natCast_iff] at *
    simpa using hkk_mod
  let v : (ZMod m)ˣ := Units.mkOfMulEqOne (k : ZMod m) (k : ZMod m) hkk_zmod
  have hv_sq : v ^ 2 = 1 := Units.ext (by simpa [sq, v] using hkk_zmod)
  let l : MulAut (Multiplicative (ZMod m)) := (mulAutZModEquivUnits m).symm v
  have hl_sq : l ^ 2 = 1 :=
    (mulAutZModEquivUnits m).injective (by rw [map_pow, MulEquiv.apply_symm_apply, hv_sq, map_one])
  have hpow_u : powAut u l = u' := by
    have hv_coe : ((mulAutZModEquivUnits m l : (ZMod m)ˣ) : ZMod m) = (k : ZMod m) := by
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [powAut_def, ← coe_mulAutZModEquivUnits_apply, hv_coe, ZMod.val_natCast, hu'_eq]
    have hum : u ^ m = 1 := hu_ord ▸ pow_orderOf_eq_one u
    have hdiv := Nat.div_add_mod k m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hum, one_pow, one_mul]
  exact ⟨u, hu_ord, l, hl_sq, by rw [hpow_u, hH_eq]⟩

/-- Over a finite field $F$, for any $d \in D(2, F)$, a diagonal cyclic subgroup
$H \in \hat{\mathcal{Y}}$ of order $m$ lies in $\mathrm{Fix}(da)$ if and only if
$H = \langle \mathrm{dia}(u, u^l) \rangle$ for some unit $u \in F^\times$ of order $m$ and some
$l \in \mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$ with $l^2 = 1$. -/
theorem mem_monomialFixedDiagCyclic_mul_swapGL_iff {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) (H : diagCyclicSubgroups F m) :
    H ∈ monomialFixedDiagCyclic F m
        ⟨d * swapGL F,
          (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
            (swapGL_mem_monomialSubgroup F)⟩ ↔
      ∃ u : Fˣ, orderOf u = m ∧
        ∃ l : MulAut (Multiplicative (ZMod m)), l ^ 2 = 1 ∧
          (H : Subgroup (GL (Fin 2) F)) =
            Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) := by
  rw [monomialFixedDiagCyclic_mul_swapGL_eq hd, mem_monomialFixedDiagCyclic_swapGL_iff]

/-- Fixed-generator characterization of $\mathrm{Fix}(a)$: given a fixed unit $u \in F^\times$ of
order $m$, $H \in \hat{\mathcal{Y}}$ lies in $\mathrm{Fix}(a)$ iff
$H = \langle \mathrm{dia}(u, u^l) \rangle$ for some involution $l$ in
$\mathrm{MulAut}(\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z}))$ satisfying $l^2 = 1$. -/
theorem mem_monomialFixedDiagCyclic_swapGL_iff_of_orderOf_eq {u : Fˣ} (hu : orderOf u = m)
    (H : diagCyclicSubgroups F m) :
    H ∈ monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩ ↔
      ∃ l : MulAut (Multiplicative (ZMod m)), l ^ 2 = 1 ∧
        (H : Subgroup (GL (Fin 2) F)) =
          Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) := by
  rw [mem_monomialFixedDiagCyclic_swapGL_iff]
  refine ⟨fun ⟨u', hu', l, hl, hH⟩ ↦
      ⟨l, hl, hH.trans ((zpowers_diag_powAut_eq_iff hu' hu).mpr rfl)⟩,
    fun ⟨l, hl, hH⟩ ↦ ⟨u, hu, l, hl, hH⟩⟩

/-- Fixed-generator characterization of $\mathrm{Fix}(da)$ for any $d \in D(2, F)$ and any fixed
unit $u \in F^\times$ of order $m$. -/
theorem mem_monomialFixedDiagCyclic_mul_swapGL_iff_of_orderOf_eq {u : Fˣ} (hu : orderOf u = m)
    {d : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2) (H : diagCyclicSubgroups F m) :
    H ∈ monomialFixedDiagCyclic F m
        ⟨d * swapGL F,
          (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
            (swapGL_mem_monomialSubgroup F)⟩ ↔
      ∃ l : MulAut (Multiplicative (ZMod m)), l ^ 2 = 1 ∧
        (H : Subgroup (GL (Fin 2) F)) =
          Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]) := by
  rw [monomialFixedDiagCyclic_mul_swapGL_eq hd,
    mem_monomialFixedDiagCyclic_swapGL_iff_of_orderOf_eq hu]

/-- Over a finite field $F$, any unit $u \in F^\times$ of multiplicative order $m$ induces a
bijection between `{l : MulAut (Multiplicative (ZMod m)) // l ^ 2 = 1}` and $\mathrm{Fix}(a)$
sending $l$ to $\langle \mathrm{dia}(u, u^l) \rangle$. -/
noncomputable def monomialFixedDiagCyclicSwapGLEquiv {u : Fˣ} (hu : orderOf u = m) :
    {l : MulAut (Multiplicative (ZMod m)) // l ^ 2 = 1} ≃
      monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩ :=
  Equiv.ofBijective
    (fun l ↦
      ⟨⟨Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l.1]),
          zpowers_diag_powAut_mem_diagCyclicSubgroups hu l.1⟩,
        (mem_monomialFixedDiagCyclic_swapGL_iff _).mpr ⟨u, hu, l.1, l.2, rfl⟩⟩)
    ⟨fun l₁ l₂ h ↦ Subtype.ext <| (zpowers_diag_powAut_eq_iff hu hu).mp
        (congrArg (fun x ↦ (x.1 : Subgroup (GL (Fin 2) F))) h),
     fun ⟨H, hH⟩ ↦ by
      obtain ⟨l, hl, hH_eq⟩ :=
        (mem_monomialFixedDiagCyclic_swapGL_iff_of_orderOf_eq hu H).mp hH
      refine ⟨⟨l, hl⟩, ?_⟩
      ext : 2
      exact hH_eq.symm⟩

/-- Coercion of `monomialFixedDiagCyclicSwapGLEquiv hu l` to `Subgroup (GL (Fin 2) F)`. -/
@[simp]
theorem coe_monomialFixedDiagCyclicSwapGLEquiv {u : Fˣ} (hu : orderOf u = m)
    (l : {l : MulAut (Multiplicative (ZMod m)) // l ^ 2 = 1}) :
    (((monomialFixedDiagCyclicSwapGLEquiv hu l :
        monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩) :
          diagCyclicSubgroups F m) : Subgroup (GL (Fin 2) F)) =
      Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l.1]) := by
  rfl

end FixedPointFiniteField

end Papers.arxiv_2409_07244
