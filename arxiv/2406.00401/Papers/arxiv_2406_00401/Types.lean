module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Normalisation

/-!
# Configuration Types, Restricted Types, and Structural Implications

This module formalizes Sections 3.1 and 4 of *Loose Hamilton paths in the 3-uniform cube
hypergraph* (`arXiv:2406.00401`) under standard Lean axioms:

- `Papers.arxiv_2406_00401.lastCoord` and `Papers.arxiv_2406_00401.initPrefix`: last-coordinate
  and `(d - 1)`-prefix projections of vertices in `Fin d → Fin 3`.
- `Papers.arxiv_2406_00401.IsTypeCanon`, `Papers.arxiv_2406_00401.IsType`,
  `Papers.arxiv_2406_00401.inC`, `Papers.arxiv_2406_00401.condC`: the five configuration types
  $t_1(d), \dots, t_5(d)$, the set $C_d$, and the inductive predicate $\mathcal{C}(d)$.
- `Papers.arxiv_2406_00401.IsPhiCanon`, `Papers.arxiv_2406_00401.IsPhi`,
  `Papers.arxiv_2406_00401.inA`, `Papers.arxiv_2406_00401.condA`: the four restricted types
  $\phi_1, \dots, \phi_4$, the set $A_d$, and the inductive predicate $\mathcal{A}(d)$.
- `Papers.arxiv_2406_00401.isType_iff_exists_split` and
  `Papers.arxiv_2406_00401.isPhi_iff_exists_split`: coordinate-invariant characterizations
  eliminating existential quantifiers over `CubeSym d`.
- `Papers.arxiv_2406_00401.observation_A_subset_C`, `Papers.arxiv_2406_00401.cor_C_implies_A`,
  `Papers.arxiv_2406_00401.prop_A_implies_lHc`, and
  `Papers.arxiv_2406_00401.claim_auxiliary_coordinates`.

## Source correspondence

- `main.tex`:
  - `main.tex:293-294`: `lastCoord`, `initPrefix`.
  - Section 3.1 (`\label{sec:configtypes}`, `main.tex:380-439`): `IsTypeCanon`, `IsType`, `inC`,
    `condC`, `IsPhiCanon`, `IsPhi`, `inA`, `condA`, `observation_A_subset_C`.
  - `\label{CausA}` (`main.tex:218`): `cor_C_implies_A`.
  - `\label{cube is lHC}` (`main.tex:239, 498-518`): `prop_A_implies_lHc`.
  - `\label{auxiliary coordinates}` (`main.tex:644-671`): `claim_auxiliary_coordinates`.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section Projections

/-- The last coordinate `v_{d}` of a vertex `v : Fin d → Fin 3` when `0 < d`. -/
def lastCoord {d : ℕ} (hd : 0 < d) (v : Fin d → Fin 3) : Fin 3 :=
  v ⟨d - 1, by omega⟩

lemma lastCoord_def {d : ℕ} (hd : 0 < d) (v : Fin d → Fin 3) :
    lastCoord hd v = v ⟨d - 1, by omega⟩ := by rfl

/-- The prefix `v_{[d - 1]}` of the first `d - 1` coordinates of `v : Fin d → Fin 3`. -/
def initPrefix {d : ℕ} (v : Fin d → Fin 3) : Fin (d - 1) → Fin 3 :=
  fun j ↦ v ⟨j.1, by have := j.isLt; omega⟩

lemma initPrefix_def {d : ℕ} (v : Fin d → Fin 3) :
    initPrefix v = fun j ↦ v ⟨j.1, by have := j.isLt; omega⟩ := by rfl

@[simp] theorem initPrefix_apply {d : ℕ} (v : Fin d → Fin 3) (j : Fin (d - 1)) :
    initPrefix v j = v ⟨j.1, by have := j.isLt; omega⟩ := by rfl

theorem lastCoord_layerVert {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) :
    lastCoord (Nat.succ_pos d) (layerVert v s) = s := by
  rw [lastCoord_def]
  have h : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
  rw [h, layerVert_last]

theorem initPrefix_layerVert {d : ℕ} (v : Fin d → Fin 3) (s : Fin 3) :
    initPrefix (layerVert v s) = v := by
  funext j
  rw [initPrefix_apply]
  have h : (⟨j.1, by have := j.isLt; omega⟩ : Fin (d + 1)) =
      (⟨j.1, by have := j.isLt; omega⟩ : Fin d).castSucc := rfl
  rw [h, layerVert_castSucc]
  rfl

@[simp] theorem lastCoord_succ {d : ℕ} (v : Fin (d + 1) → Fin 3) :
    lastCoord (Nat.succ_pos d) v = v (Fin.last d) := by
  rw [lastCoord_def]
  congr 1

@[simp] theorem initPrefix_succ {d : ℕ} (v : Fin (d + 1) → Fin 3) :
    initPrefix v = Fin.init v := by
  funext j
  simp [initPrefix_apply, Fin.init]
  congr 1

end Projections

section ConfigurationTypes

/-- Canonical (unpermuted, last-coordinate-split) predicate for configuration type `t_i(d)`
(`i = t + 1 ∈ {1, ..., 5}`, `main.tex:387-393`). -/
def IsTypeCanon (t : Fin 5) {d : ℕ} (c : Config d) : Prop :=
  ∃ hd : 0 < d,
    match t with
    | 0 => lastCoord hd c.a = 0 ∧ lastCoord hd c.x = 0 ∧
        lastCoord hd c.b = 1 ∧ lastCoord hd c.y = 2 ∧
        initPrefix c.a ∉ ({initPrefix c.b, initPrefix c.x, initPrefix c.y} : Set _)
    | 1 => lastCoord hd c.a = 0 ∧ lastCoord hd c.b = 0 ∧
        lastCoord hd c.x = 1 ∧ lastCoord hd c.y = 2 ∧
        initPrefix c.a ∉ ({initPrefix c.b, initPrefix c.x, initPrefix c.y} : Set _)
    | 2 => lastCoord hd c.a = 0 ∧ lastCoord hd c.x = 0 ∧
        lastCoord hd c.b = 1 ∧ lastCoord hd c.y = 1
    | 3 => lastCoord hd c.a = 0 ∧ lastCoord hd c.b = 1 ∧
        lastCoord hd c.x = 1 ∧ lastCoord hd c.y = 2 ∧
        initPrefix c.b ∉ ({initPrefix c.a, initPrefix c.x, initPrefix c.y} : Set _)
    | 4 => lastCoord hd c.a = 0 ∧ lastCoord hd c.b = 0 ∧
        lastCoord hd c.x = 1 ∧ lastCoord hd c.y = 2 ∧
        initPrefix c.b ∉ ({initPrefix c.a, initPrefix c.x, initPrefix c.y} : Set _)

theorem isTypeCanon_iff (t : Fin 5) {d : ℕ} (c : Config d) :
    IsTypeCanon t c ↔
      ∃ hd : 0 < d,
        match t with
        | 0 => lastCoord hd c.a = 0 ∧ lastCoord hd c.x = 0 ∧
            lastCoord hd c.b = 1 ∧ lastCoord hd c.y = 2 ∧
            initPrefix c.a ∉ ({initPrefix c.b, initPrefix c.x, initPrefix c.y} : Set _)
        | 1 => lastCoord hd c.a = 0 ∧ lastCoord hd c.b = 0 ∧
            lastCoord hd c.x = 1 ∧ lastCoord hd c.y = 2 ∧
            initPrefix c.a ∉ ({initPrefix c.b, initPrefix c.x, initPrefix c.y} : Set _)
        | 2 => lastCoord hd c.a = 0 ∧ lastCoord hd c.x = 0 ∧
            lastCoord hd c.b = 1 ∧ lastCoord hd c.y = 1
        | 3 => lastCoord hd c.a = 0 ∧ lastCoord hd c.b = 1 ∧
            lastCoord hd c.x = 1 ∧ lastCoord hd c.y = 2 ∧
            initPrefix c.b ∉ ({initPrefix c.a, initPrefix c.x, initPrefix c.y} : Set _)
        | 4 => lastCoord hd c.a = 0 ∧ lastCoord hd c.b = 0 ∧
            lastCoord hd c.x = 1 ∧ lastCoord hd c.y = 2 ∧
            initPrefix c.b ∉ ({initPrefix c.a, initPrefix c.x, initPrefix c.y} : Set _) := by
  rfl

/-- A configuration `c : Config d` is of type `t_i(d)` (`i = t + 1`) if it is symmetry-equivalent
(up to `CubeSym d` and possibly swapping `x, y`) to a canonical configuration of type `t_i(d)`. -/
def IsType (t : Fin 5) {d : ℕ} (c : Config d) : Prop :=
  ∃ c' : Config d, SymEquiv c c' ∧ IsTypeCanon t c'

theorem isType_iff (t : Fin 5) {d : ℕ} (c : Config d) :
    IsType t c ↔ ∃ c' : Config d, SymEquiv c c' ∧ IsTypeCanon t c' := by rfl

theorem isType_refl_of_canon {t : Fin 5} {d : ℕ} {c : Config d} (h : IsTypeCanon t c) :
    IsType t c :=
  ⟨c, symEquiv_refl c, h⟩

theorem isType_of_symEquiv {t : Fin 5} {d : ℕ} {c₁ c₂ : Config d}
    (hsym : SymEquiv c₁ c₂) (ht : IsType t c₁) : IsType t c₂ := by
  obtain ⟨c', h1, h2⟩ := ht
  exact ⟨c', symEquiv_trans (symEquiv_symm hsym) h1, h2⟩

theorem isType_iff_of_symEquiv {t : Fin 5} {d : ℕ} {c₁ c₂ : Config d}
    (hsym : SymEquiv c₁ c₂) : IsType t c₁ ↔ IsType t c₂ :=
  ⟨isType_of_symEquiv hsym, isType_of_symEquiv (symEquiv_symm hsym)⟩

/-- The set $C_d$ of all normalized configurations of type $t_1(d), \dots, t_5(d)$. -/
def inC {d : ℕ} (c : Config d) : Prop :=
  c.Normalized ∧ ∃ t : Fin 5, IsType t c

theorem inC_iff {d : ℕ} (c : Config d) :
    inC c ↔ c.Normalized ∧ ∃ t : Fin 5, IsType t c := by rfl

/-- The inductive predicate $\mathcal{C}(d)$ asserting that every configuration in $C_d$ is
covered by a loose path. -/
def condC (d : ℕ) : Prop :=
  ∀ c : Config d, inC c → c.Covered

theorem condC_iff (d : ℕ) :
    condC d ↔ ∀ c : Config d, inC c → c.Covered := by rfl

theorem condC_iff_all_types (d : ℕ) :
    condC d ↔ ∀ c : Config d, (∃ t : Fin 5, IsType t c) → c.Covered := by
  constructor
  · intro hC c ⟨t, ht⟩
    have hnorm : (normalizeConfig c).Normalized :=
      (normalized_iff_eq_normalize (normalizeConfig c)).mpr (normalizeConfig_idem c)
    have hsym : SymEquiv c (normalizeConfig c) := symEquiv_normalizeConfig c
    have ht' : IsType t (normalizeConfig c) := isType_of_symEquiv hsym ht
    exact (symEquiv_iff_covered hsym).mpr (hC (normalizeConfig c) ⟨hnorm, t, ht'⟩)
  · intro hall c ⟨_, ht⟩
    exact hall c ht

end ConfigurationTypes

section RestrictedTypes

/-- Canonical (unpermuted, last-coordinate-split) predicate for restricted type $\phi_i$
(`i = p + 1 ∈ {1, ..., 4}`, `main.tex:422-425`). -/
def IsPhiCanon (p : Fin 4) {d : ℕ} (c : Config d) : Prop :=
  match p with
  | 0 => IsTypeCanon 0 c ∧
      ∃ i : Fin (d - 1), c.b ⟨i.1, by have := i.isLt; omega⟩ ∈
        ({c.a ⟨i.1, by have := i.isLt; omega⟩,
          c.x ⟨i.1, by have := i.isLt; omega⟩,
          c.y ⟨i.1, by have := i.isLt; omega⟩} : Set (Fin 3))
  | 1 => (IsTypeCanon 1 c ∨ IsTypeCanon 4 c) ∧
      ∃ i j : Fin (d - 1), i ≠ j ∧
        ∃ u ∈ ({c.a, c.b} : Set (Fin d → Fin 3)),
          ∃ v ∈ ({c.x, c.y} : Set (Fin d → Fin 3)),
            u ⟨i.1, by have := i.isLt; omega⟩ = v ⟨i.1, by have := i.isLt; omega⟩ ∧
            u ⟨j.1, by have := j.isLt; omega⟩ = v ⟨j.1, by have := j.isLt; omega⟩
  | 2 => IsTypeCanon 2 c ∧
      ∃ i : Fin (d - 1),
        c.a ⟨i.1, by have := i.isLt; omega⟩ = c.y ⟨i.1, by have := i.isLt; omega⟩ ∨
        c.b ⟨i.1, by have := i.isLt; omega⟩ = c.x ⟨i.1, by have := i.isLt; omega⟩
  | 3 => IsTypeCanon 3 c ∧
      ∃ i : Fin (d - 1), c.a ⟨i.1, by have := i.isLt; omega⟩ ∈
        ({c.b ⟨i.1, by have := i.isLt; omega⟩,
          c.x ⟨i.1, by have := i.isLt; omega⟩,
          c.y ⟨i.1, by have := i.isLt; omega⟩} : Set (Fin 3))

theorem isPhiCanon_iff (p : Fin 4) {d : ℕ} (c : Config d) :
    IsPhiCanon p c ↔
      match p with
      | 0 => IsTypeCanon 0 c ∧
          ∃ i : Fin (d - 1), c.b ⟨i.1, by have := i.isLt; omega⟩ ∈
            ({c.a ⟨i.1, by have := i.isLt; omega⟩,
              c.x ⟨i.1, by have := i.isLt; omega⟩,
              c.y ⟨i.1, by have := i.isLt; omega⟩} : Set (Fin 3))
      | 1 => (IsTypeCanon 1 c ∨ IsTypeCanon 4 c) ∧
          ∃ i j : Fin (d - 1), i ≠ j ∧
            ∃ u ∈ ({c.a, c.b} : Set (Fin d → Fin 3)),
              ∃ v ∈ ({c.x, c.y} : Set (Fin d → Fin 3)),
                u ⟨i.1, by have := i.isLt; omega⟩ = v ⟨i.1, by have := i.isLt; omega⟩ ∧
                u ⟨j.1, by have := j.isLt; omega⟩ = v ⟨j.1, by have := j.isLt; omega⟩
      | 2 => IsTypeCanon 2 c ∧
          ∃ i : Fin (d - 1),
            c.a ⟨i.1, by have := i.isLt; omega⟩ = c.y ⟨i.1, by have := i.isLt; omega⟩ ∨
            c.b ⟨i.1, by have := i.isLt; omega⟩ = c.x ⟨i.1, by have := i.isLt; omega⟩
      | 3 => IsTypeCanon 3 c ∧
          ∃ i : Fin (d - 1), c.a ⟨i.1, by have := i.isLt; omega⟩ ∈
            ({c.b ⟨i.1, by have := i.isLt; omega⟩,
              c.x ⟨i.1, by have := i.isLt; omega⟩,
              c.y ⟨i.1, by have := i.isLt; omega⟩} : Set (Fin 3)) := by rfl

/-- A configuration `c : Config d` is of restricted type $\phi_i$ (`i = p + 1`) if it is
symmetry-equivalent to a canonical configuration of type $\phi_i$. -/
def IsPhi (p : Fin 4) {d : ℕ} (c : Config d) : Prop :=
  ∃ c' : Config d, SymEquiv c c' ∧ IsPhiCanon p c'

theorem isPhi_iff (p : Fin 4) {d : ℕ} (c : Config d) :
    IsPhi p c ↔ ∃ c' : Config d, SymEquiv c c' ∧ IsPhiCanon p c' := by rfl

theorem isPhi_refl_of_canon {p : Fin 4} {d : ℕ} {c : Config d} (h : IsPhiCanon p c) :
    IsPhi p c :=
  ⟨c, symEquiv_refl c, h⟩

theorem isPhi_of_symEquiv {p : Fin 4} {d : ℕ} {c₁ c₂ : Config d}
    (hsym : SymEquiv c₁ c₂) (hp : IsPhi p c₁) : IsPhi p c₂ := by
  obtain ⟨c', h1, h2⟩ := hp
  exact ⟨c', symEquiv_trans (symEquiv_symm hsym) h1, h2⟩

theorem isPhi_iff_of_symEquiv {p : Fin 4} {d : ℕ} {c₁ c₂ : Config d}
    (hsym : SymEquiv c₁ c₂) : IsPhi p c₁ ↔ IsPhi p c₂ :=
  ⟨isPhi_of_symEquiv hsym, isPhi_of_symEquiv (symEquiv_symm hsym)⟩

/-- The set $A_d$ of all normalized configurations of restricted types
$\phi_1, \dots, \phi_4$. -/
def inA {d : ℕ} (c : Config d) : Prop :=
  c.Normalized ∧ ∃ p : Fin 4, IsPhi p c

theorem inA_iff {d : ℕ} (c : Config d) :
    inA c ↔ c.Normalized ∧ ∃ p : Fin 4, IsPhi p c := by rfl

/-- The inductive predicate $\mathcal{A}(d)$ asserting that every configuration in $A_d$ is
covered by a loose path. -/
def condA (d : ℕ) : Prop :=
  ∀ c : Config d, inA c → c.Covered

theorem condA_iff (d : ℕ) :
    condA d ↔ ∀ c : Config d, inA c → c.Covered := by rfl

theorem condA_iff_all_phis (d : ℕ) :
    condA d ↔ ∀ c : Config d, (∃ p : Fin 4, IsPhi p c) → c.Covered := by
  constructor
  · intro hA c ⟨p, hp⟩
    have hnorm : (normalizeConfig c).Normalized :=
      (normalized_iff_eq_normalize (normalizeConfig c)).mpr (normalizeConfig_idem c)
    have hsym : SymEquiv c (normalizeConfig c) := symEquiv_normalizeConfig c
    have hp' : IsPhi p (normalizeConfig c) := isPhi_of_symEquiv hsym hp
    exact (symEquiv_iff_covered hsym).mpr (hA (normalizeConfig c) ⟨hnorm, p, hp'⟩)
  · intro hall c ⟨_, hp⟩
    exact hall c hp

end RestrictedTypes

section SplitAndSymmetries

private def permTo012 (u₀ u₁ : Fin 3) (h01 : u₀ ≠ u₁) : Equiv.Perm (Fin 3) :=
  let u₂ : Fin 3 := -(u₀ + u₁)
  { toFun := fun x ↦ if x = u₀ then 0 else if x = u₁ then 1 else 2
    invFun := ![u₀, u₁, u₂]
    left_inv := fun x ↦ by
      fin_cases u₀ <;> fin_cases u₁ <;> fin_cases x <;>
        first | exact absurd rfl h01 | decide
    right_inv := fun y ↦ by
      fin_cases u₀ <;> fin_cases u₁ <;> fin_cases y <;>
        first | exact absurd rfl h01 | decide }

private lemma permTo012_first (u₀ u₁ : Fin 3) (h01 : u₀ ≠ u₁) :
    permTo012 u₀ u₁ h01 u₀ = 0 := by
  simp [permTo012]

private lemma permTo012_second (u₀ u₁ : Fin 3) (h01 : u₀ ≠ u₁) :
    permTo012 u₀ u₁ h01 u₁ = 1 := by
  simp [permTo012, h01.symm]

private lemma permTo012_third (u₀ u₁ : Fin 3) (h01 : u₀ ≠ u₁) {x : Fin 3}
    (hx0 : x ≠ u₀) (hx1 : x ≠ u₁) : permTo012 u₀ u₁ h01 x = 2 := by
  simp [permTo012, hx0, hx1]

private def splitSym {d : ℕ} (hd : 0 < d) (i : Fin d) (π : Equiv.Perm (Fin 3)) : CubeSym d where
  coordPerm := Equiv.swap i ⟨d - 1, by omega⟩
  valPerm k := if k = ⟨d - 1, by omega⟩ then π else Equiv.refl (Fin 3)

private lemma lastCoord_apply {d : ℕ} (g : CubeSym d) (hd : 0 < d) (v : Fin d → Fin 3) :
    lastCoord hd (g.apply v) =
      g.valPerm ⟨d - 1, by omega⟩ (v (g.coordPerm.symm ⟨d - 1, by omega⟩)) := by
  rw [lastCoord_def, CubeSym.apply_coord]

private lemma lastCoord_splitSym_apply {d : ℕ} (hd : 0 < d) (i : Fin d)
    (π : Equiv.Perm (Fin 3)) (v : Fin d → Fin 3) :
    lastCoord hd ((splitSym hd i π).apply v) = π (v i) := by
  rw [lastCoord_apply]
  simp [splitSym, Equiv.swap_apply_right]

private lemma splitSym_coordPerm_ne_last {d : ℕ} (hd : 0 < d) (i : Fin d)
    (π : Equiv.Perm (Fin 3)) {j : Fin d} (hj : j ≠ i) :
    (splitSym hd i π).coordPerm j ≠ ⟨d - 1, by omega⟩ := by
  intro h
  apply hj
  exact (Equiv.swap i ⟨d - 1, by omega⟩).injective
    (h.trans (Equiv.swap_apply_left i ⟨d - 1, by omega⟩).symm)

private lemma splitSym_coordPerm_lt {d : ℕ} (hd : 0 < d) (i : Fin d)
    (π : Equiv.Perm (Fin 3)) {j : Fin d} (hj : j ≠ i) :
    ((splitSym hd i π).coordPerm j).1 < d - 1 := by
  have hne := splitSym_coordPerm_ne_last hd i π hj
  have hlt := ((splitSym hd i π).coordPerm j).isLt
  have hv : ((splitSym hd i π).coordPerm j).1 ≠ d - 1 :=
    fun h ↦ hne (Fin.ext h)
  omega

private lemma splitSym_apply_at {d : ℕ} (hd : 0 < d) (i : Fin d)
    (π : Equiv.Perm (Fin 3)) {j : Fin d} (hj : j ≠ i) (v : Fin d → Fin 3) :
    (splitSym hd i π).apply v ((splitSym hd i π).coordPerm j) = v j := by
  have hne := splitSym_coordPerm_ne_last hd i π hj
  rw [CubeSym.apply_coord]
  have hne' : Equiv.swap i ⟨d - 1, by omega⟩ j ≠ ⟨d - 1, by omega⟩ := hne
  simp [splitSym, hne']

private lemma initPrefix_apply_ne_iff {d : ℕ} (g : CubeSym d) (hd : 0 < d)
    (u v : Fin d → Fin 3) :
    initPrefix (g.apply u) ≠ initPrefix (g.apply v) ↔
      ∃ j : Fin d, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ u j ≠ v j := by
  constructor
  · intro hne
    have hk : ∃ k : Fin (d - 1), initPrefix (g.apply u) k ≠ initPrefix (g.apply v) k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k, hk⟩ := hk
    let k' : Fin d := ⟨k.1, by have := k.isLt; omega⟩
    have hk'_ne : k' ≠ ⟨d - 1, by omega⟩ := by
      intro heq
      have h1 : k.1 = d - 1 := congrArg Fin.val heq
      have := k.isLt
      omega
    refine ⟨g.coordPerm.symm k', g.coordPerm.symm.injective.ne hk'_ne, fun h_eq ↦ hk ?_⟩
    simp only [initPrefix_apply, CubeSym.apply_coord]
    exact congrArg (g.valPerm k') h_eq
  · rintro ⟨j, hj, huv⟩ heq
    let m : Fin d := g.coordPerm j
    have hm_ne : m ≠ ⟨d - 1, by omega⟩ := by
      intro hm
      apply hj
      have := congrArg g.coordPerm.symm hm
      simpa [m] using this
    have hm_lt : m.1 < d - 1 := by
      have hm1 := m.isLt
      have hne : m.1 ≠ d - 1 := fun h ↦ hm_ne (Fin.ext h)
      omega
    let k : Fin (d - 1) := ⟨m.1, hm_lt⟩
    have hcon := congrFun heq k
    simp only [initPrefix_apply, CubeSym.apply_coord] at hcon
    have hk_eq : (⟨k.1, by have := k.isLt; omega⟩ : Fin d) = m := Fin.ext rfl
    rw [hk_eq] at hcon
    have hinv : g.coordPerm.symm m = j := by simp [m]
    rw [hinv] at hcon
    exact huv ((g.valPerm m).injective hcon)

private def typeSplitCore (t : Fin 5) {d : ℕ} (c₀ : Config d) (i : Fin d) : Prop :=
  match t with
  | 0 => c₀.a i = c₀.x i ∧ c₀.a i ≠ c₀.b i ∧ c₀.a i ≠ c₀.y i ∧ c₀.b i ≠ c₀.y i ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.a j ≠ c₀.b j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.a j ≠ c₀.x j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.a j ≠ c₀.y j)
  | 1 => c₀.a i = c₀.b i ∧ c₀.a i ≠ c₀.x i ∧ c₀.a i ≠ c₀.y i ∧ c₀.x i ≠ c₀.y i ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.a j ≠ c₀.b j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.a j ≠ c₀.x j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.a j ≠ c₀.y j)
  | 2 => c₀.a i = c₀.x i ∧ c₀.b i = c₀.y i ∧ c₀.a i ≠ c₀.b i
  | 3 => c₀.b i = c₀.x i ∧ c₀.a i ≠ c₀.b i ∧ c₀.a i ≠ c₀.y i ∧ c₀.b i ≠ c₀.y i ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.b j ≠ c₀.a j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.b j ≠ c₀.x j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.b j ≠ c₀.y j)
  | 4 => c₀.a i = c₀.b i ∧ c₀.a i ≠ c₀.x i ∧ c₀.a i ≠ c₀.y i ∧ c₀.x i ≠ c₀.y i ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.b j ≠ c₀.a j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.b j ≠ c₀.x j) ∧
      (∃ j : Fin d, j ≠ i ∧ c₀.b j ≠ c₀.y j)

private lemma isTypeCanon_applyConfig_to_core (t : Fin 5) {d : ℕ} (g : CubeSym d)
    (c₀ : Config d) (h : IsTypeCanon t (g.applyConfig c₀)) :
    ∃ _ : 0 < d, typeSplitCore t c₀ (g.coordPerm.symm ⟨d - 1, by omega⟩) := by
  rcases h with ⟨hd, hcan⟩
  refine ⟨hd, ?_⟩
  let π := g.valPerm ⟨d - 1, by omega⟩
  fin_cases t
  · simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, lastCoord_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hcan
    rcases hcan with ⟨ha0, hx0, hb1, hy2, hnab, hnax, hnay⟩
    refine ⟨π.injective (ha0.trans hx0.symm), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.b).mp hnab,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.x).mp hnax,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.y).mp hnay⟩
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hb1)) (by decide)
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hy2)) (by decide)
    · exact absurd (hb1.symm.trans ((congrArg π h).trans hy2)) (by decide)
  · simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, lastCoord_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hcan
    rcases hcan with ⟨ha0, hb0, hx1, hy2, hnab, hnax, hnay⟩
    refine ⟨π.injective (ha0.trans hb0.symm), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.b).mp hnab,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.x).mp hnax,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.y).mp hnay⟩
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hx1)) (by decide)
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hy2)) (by decide)
    · exact absurd (hx1.symm.trans ((congrArg π h).trans hy2)) (by decide)
  · simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, lastCoord_apply] at hcan
    rcases hcan with ⟨ha0, hx0, hb1, hy1⟩
    refine ⟨π.injective (ha0.trans hx0.symm), π.injective (hb1.trans hy1.symm), fun h ↦ ?_⟩
    exact absurd (ha0.symm.trans ((congrArg π h).trans hb1)) (by decide)
  · simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, lastCoord_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hcan
    rcases hcan with ⟨ha0, hb1, hx1, hy2, hnba, hnbx, hnby⟩
    refine ⟨π.injective (hb1.trans hx1.symm), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.a).mp hnba,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.x).mp hnbx,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.y).mp hnby⟩
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hb1)) (by decide)
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hy2)) (by decide)
    · exact absurd (hb1.symm.trans ((congrArg π h).trans hy2)) (by decide)
  · simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, lastCoord_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hcan
    rcases hcan with ⟨ha0, hb0, hx1, hy2, hnba, hnbx, hnby⟩
    refine ⟨π.injective (ha0.trans hb0.symm), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.a).mp hnba,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.x).mp hnbx,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.y).mp hnby⟩
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hx1)) (by decide)
    · exact absurd (ha0.symm.trans ((congrArg π h).trans hy2)) (by decide)
    · exact absurd (hx1.symm.trans ((congrArg π h).trans hy2)) (by decide)

private lemma splitSym_isTypeCanon_of_core (t : Fin 5) {d : ℕ} (i : Fin d)
    (c₀ : Config d) (h : typeSplitCore t c₀ i) :
    ∃ π : Equiv.Perm (Fin 3), IsTypeCanon t ((splitSym (Fin.pos i) i π).applyConfig c₀) := by
  let hd : 0 < d := Fin.pos i
  fin_cases t
  · rcases h with ⟨hax, hab, hay, hby, hnab, hnax, hnay⟩
    let π := permTo012 (c₀.a i) (c₀.b i) hab
    let g := splitSym hd i π
    have hi : g.coordPerm.symm ⟨d - 1, by omega⟩ = i := by simp [g, splitSym]
    refine ⟨π, hd, ?_⟩
    simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_, ?_,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.b).mpr (hi ▸ hnab),
      (initPrefix_apply_ne_iff g hd c₀.a c₀.x).mpr (hi ▸ hnax),
      (initPrefix_apply_ne_iff g hd c₀.a c₀.y).mpr (hi ▸ hnay)⟩
    · rw [lastCoord_splitSym_apply]; exact permTo012_first _ _ hab
    · rw [lastCoord_splitSym_apply, ← hax]; exact permTo012_first _ _ hab
    · rw [lastCoord_splitSym_apply]; exact permTo012_second _ _ hab
    · rw [lastCoord_splitSym_apply]; exact permTo012_third _ _ hab hay.symm hby.symm
  · rcases h with ⟨hab, hax, hay, hxy, hnab, hnax, hnay⟩
    let π := permTo012 (c₀.a i) (c₀.x i) hax
    let g := splitSym hd i π
    have hi : g.coordPerm.symm ⟨d - 1, by omega⟩ = i := by simp [g, splitSym]
    refine ⟨π, hd, ?_⟩
    simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_, ?_,
      (initPrefix_apply_ne_iff g hd c₀.a c₀.b).mpr (hi ▸ hnab),
      (initPrefix_apply_ne_iff g hd c₀.a c₀.x).mpr (hi ▸ hnax),
      (initPrefix_apply_ne_iff g hd c₀.a c₀.y).mpr (hi ▸ hnay)⟩
    · rw [lastCoord_splitSym_apply]; exact permTo012_first _ _ hax
    · rw [lastCoord_splitSym_apply, ← hab]; exact permTo012_first _ _ hax
    · rw [lastCoord_splitSym_apply]; exact permTo012_second _ _ hax
    · rw [lastCoord_splitSym_apply]; exact permTo012_third _ _ hax hay.symm hxy.symm
  · rcases h with ⟨hax, hby, hab⟩
    let π := permTo012 (c₀.a i) (c₀.b i) hab
    refine ⟨π, hd, ?_⟩
    simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lastCoord_splitSym_apply]; exact permTo012_first _ _ hab
    · rw [lastCoord_splitSym_apply, ← hax]; exact permTo012_first _ _ hab
    · rw [lastCoord_splitSym_apply]; exact permTo012_second _ _ hab
    · rw [lastCoord_splitSym_apply, ← hby]; exact permTo012_second _ _ hab
  · rcases h with ⟨hbx, hab, hay, hby, hnba, hnbx, hnby⟩
    let π := permTo012 (c₀.a i) (c₀.b i) hab
    let g := splitSym hd i π
    have hi : g.coordPerm.symm ⟨d - 1, by omega⟩ = i := by simp [g, splitSym]
    refine ⟨π, hd, ?_⟩
    simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_, ?_,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.a).mpr (hi ▸ hnba),
      (initPrefix_apply_ne_iff g hd c₀.b c₀.x).mpr (hi ▸ hnbx),
      (initPrefix_apply_ne_iff g hd c₀.b c₀.y).mpr (hi ▸ hnby)⟩
    · rw [lastCoord_splitSym_apply]; exact permTo012_first _ _ hab
    · rw [lastCoord_splitSym_apply]; exact permTo012_second _ _ hab
    · rw [lastCoord_splitSym_apply, ← hbx]; exact permTo012_second _ _ hab
    · rw [lastCoord_splitSym_apply]; exact permTo012_third _ _ hab hay.symm hby.symm
  · rcases h with ⟨hab, hax, hay, hxy, hnba, hnbx, hnby⟩
    let π := permTo012 (c₀.a i) (c₀.x i) hax
    let g := splitSym hd i π
    have hi : g.coordPerm.symm ⟨d - 1, by omega⟩ = i := by simp [g, splitSym]
    refine ⟨π, hd, ?_⟩
    simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_, ?_,
      (initPrefix_apply_ne_iff g hd c₀.b c₀.a).mpr (hi ▸ hnba),
      (initPrefix_apply_ne_iff g hd c₀.b c₀.x).mpr (hi ▸ hnbx),
      (initPrefix_apply_ne_iff g hd c₀.b c₀.y).mpr (hi ▸ hnby)⟩
    · rw [lastCoord_splitSym_apply]; exact permTo012_first _ _ hax
    · rw [lastCoord_splitSym_apply, ← hab]; exact permTo012_first _ _ hax
    · rw [lastCoord_splitSym_apply]; exact permTo012_second _ _ hax
    · rw [lastCoord_splitSym_apply]; exact permTo012_third _ _ hax hay.symm hxy.symm

/-- Coordinate-invariant characterization of `IsType t c` eliminating existential quantification
over `CubeSym d`. -/
theorem isType_iff_exists_split (t : Fin 5) {d : ℕ} (c : Config d) :
    IsType t c ↔ ∃ (i : Fin d) (sw : Bool),
      let x' := if sw then c.y else c.x
      let y' := if sw then c.x else c.y
      match t with
      | 0 => c.a i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ c.b j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ x' j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ y' j)
      | 1 => c.a i = c.b i ∧ c.a i ≠ x' i ∧ c.a i ≠ y' i ∧ x' i ≠ y' i ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ c.b j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ x' j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ y' j)
      | 2 => c.a i = x' i ∧ c.b i = y' i ∧ c.a i ≠ c.b i
      | 3 => c.b i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ c.a j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ x' j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ y' j)
      | 4 => c.a i = c.b i ∧ c.a i ≠ x' i ∧ c.a i ≠ y' i ∧ x' i ≠ y' i ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ c.a j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ x' j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ y' j) := by
  constructor
  · rintro ⟨c', hsym, hcan⟩
    rw [symEquiv_def] at hsym
    obtain ⟨g, sw, rfl⟩ := hsym
    obtain ⟨hd, hcore⟩ := isTypeCanon_applyConfig_to_core t g (if sw then c.swapXY else c) hcan
    refine ⟨g.coordPerm.symm ⟨d - 1, by omega⟩, sw, ?_⟩
    dsimp only
    fin_cases t <;> cases sw <;> simpa [typeSplitCore] using hcore
  · rintro ⟨i, sw, hsplit⟩
    let c₀ := if sw then c.swapXY else c
    have hcore : typeSplitCore t c₀ i := by
      dsimp only at hsplit
      cases sw <;> fin_cases t <;> simpa [c₀, typeSplitCore] using hsplit
    obtain ⟨π, hcan⟩ := splitSym_isTypeCanon_of_core t i c₀ hcore
    exact ⟨(splitSym (Fin.pos i) i π).applyConfig c₀,
      symEquiv_def.mpr ⟨splitSym (Fin.pos i) i π, sw, rfl⟩, hcan⟩

private lemma prefix_coord_ne_last {d : ℕ} (g : CubeSym d) (hd : 0 < d) (k : Fin (d - 1)) :
    g.coordPerm.symm ⟨k.1, by have := k.isLt; omega⟩ ≠
      g.coordPerm.symm ⟨d - 1, by omega⟩ := by
  apply g.coordPerm.symm.injective.ne
  intro h
  have hk : k.1 = d - 1 := congrArg Fin.val h
  have := k.isLt
  omega

private lemma prefix_apply_eq_iff {d : ℕ} (g : CubeSym d) (k : Fin (d - 1))
    (u v : Fin d → Fin 3) :
    g.apply u ⟨k.1, by have := k.isLt; omega⟩ = g.apply v ⟨k.1, by have := k.isLt; omega⟩ ↔
      u (g.coordPerm.symm ⟨k.1, by have := k.isLt; omega⟩) =
        v (g.coordPerm.symm ⟨k.1, by have := k.isLt; omega⟩) := by
  simp only [CubeSym.apply_coord]
  exact (g.valPerm _).injective.eq_iff

private lemma splitSym_prefix_eq {d : ℕ} (hd : 0 < d) (i : Fin d) (π : Equiv.Perm (Fin 3))
    {j : Fin d} (hj : j ≠ i) (u : Fin d → Fin 3) :
    (splitSym hd i π).apply u
      ⟨((splitSym hd i π).coordPerm j).1, by
        have := splitSym_coordPerm_lt hd i π hj; omega⟩ = u j := by
  have h1 : (⟨((splitSym hd i π).coordPerm j).1, by
      have := splitSym_coordPerm_lt hd i π hj; omega⟩ : Fin d) =
      (splitSym hd i π).coordPerm j := Fin.ext rfl
  rw [h1]
  exact splitSym_apply_at hd i π hj u

/-- Coordinate-invariant characterization of `IsPhi p c` eliminating existential quantification
over `CubeSym d`. -/
theorem isPhi_iff_exists_split (p : Fin 4) {d : ℕ} (c : Config d) :
    IsPhi p c ↔ ∃ (i : Fin d) (sw : Bool),
      let x' := if sw then c.y else c.x
      let y' := if sw then c.x else c.y
      match p with
      | 0 => c.a i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ c.b j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ x' j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.a j ≠ y' j) ∧
          (∃ j : Fin d, j ≠ i ∧ (c.b j = c.a j ∨ c.b j = x' j ∨ c.b j = y' j))
      | 1 => c.a i = c.b i ∧ c.a i ≠ x' i ∧ c.a i ≠ y' i ∧ x' i ≠ y' i ∧
          (((∃ j : Fin d, j ≠ i ∧ c.a j ≠ c.b j) ∧
            (∃ j : Fin d, j ≠ i ∧ c.a j ≠ x' j) ∧
            (∃ j : Fin d, j ≠ i ∧ c.a j ≠ y' j)) ∨
           ((∃ j : Fin d, j ≠ i ∧ c.b j ≠ c.a j) ∧
            (∃ j : Fin d, j ≠ i ∧ c.b j ≠ x' j) ∧
            (∃ j : Fin d, j ≠ i ∧ c.b j ≠ y' j))) ∧
          (∃ j₁ j₂ : Fin d, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧
            ((c.a j₁ = x' j₁ ∧ c.a j₂ = x' j₂) ∨
             (c.a j₁ = y' j₁ ∧ c.a j₂ = y' j₂) ∨
             (c.b j₁ = x' j₁ ∧ c.b j₂ = x' j₂) ∨
             (c.b j₁ = y' j₁ ∧ c.b j₂ = y' j₂)))
      | 2 => c.a i = x' i ∧ c.b i = y' i ∧ c.a i ≠ c.b i ∧
          (∃ j : Fin d, j ≠ i ∧ (c.a j = y' j ∨ c.b j = x' j))
      | 3 => c.b i = x' i ∧ c.a i ≠ c.b i ∧ c.a i ≠ y' i ∧ c.b i ≠ y' i ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ c.a j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ x' j) ∧
          (∃ j : Fin d, j ≠ i ∧ c.b j ≠ y' j) ∧
          (∃ j : Fin d, j ≠ i ∧ (c.a j = c.b j ∨ c.a j = x' j ∨ c.a j = y' j)) := by
  constructor
  · rintro ⟨c', hsym, hcan⟩
    rw [symEquiv_def] at hsym
    obtain ⟨g, sw, rfl⟩ := hsym
    let c₀ := if sw then c.swapXY else c
    have ha_eq : c₀.a = c.a := by cases sw <;> simp [c₀]
    have hb_eq : c₀.b = c.b := by cases sw <;> simp [c₀]
    have hx_eq : c₀.x = if sw then c.y else c.x := by cases sw <;> simp [c₀]
    have hy_eq : c₀.y = if sw then c.x else c.y := by cases sw <;> simp [c₀]
    fin_cases p
    · rcases hcan with ⟨htc, k, hk⟩
      obtain ⟨hd, hcore⟩ := isTypeCanon_applyConfig_to_core 0 g c₀ htc
      refine ⟨g.coordPerm.symm ⟨d - 1, by omega⟩, sw, ?_⟩
      dsimp only
      rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq]
      rcases hcore with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7,
        g.coordPerm.symm ⟨k.1, by have := k.isLt; omega⟩, prefix_coord_ne_last g hd k, ?_⟩
      simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
        CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff,
        prefix_apply_eq_iff] at hk
      exact hk
    · rcases hcan with ⟨htc, k₁, k₂, hk12, u, hu, v, hv, h1, h2⟩
      refine ⟨g.coordPerm.symm ⟨d - 1, by
        rcases htc with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega⟩, sw, ?_⟩
      dsimp only
      rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq]
      have hrow : typeSplitCore 1 c₀ (g.coordPerm.symm ⟨d - 1, by
          rcases htc with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega⟩) ∨
          typeSplitCore 4 c₀ (g.coordPerm.symm ⟨d - 1, by
            rcases htc with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega⟩) := by
        rcases htc with h1' | h4'
        · exact Or.inl (isTypeCanon_applyConfig_to_core 1 g c₀ h1').2
        · exact Or.inr (isTypeCanon_applyConfig_to_core 4 g c₀ h4').2
      have hd : 0 < d := by rcases htc with ⟨hd, _⟩ | ⟨hd, _⟩ <;> exact hd
      have hmain : c₀.a (g.coordPerm.symm ⟨d - 1, by omega⟩) =
            c₀.b (g.coordPerm.symm ⟨d - 1, by omega⟩) ∧
          c₀.a (g.coordPerm.symm ⟨d - 1, by omega⟩) ≠
            c₀.x (g.coordPerm.symm ⟨d - 1, by omega⟩) ∧
          c₀.a (g.coordPerm.symm ⟨d - 1, by omega⟩) ≠
            c₀.y (g.coordPerm.symm ⟨d - 1, by omega⟩) ∧
          c₀.x (g.coordPerm.symm ⟨d - 1, by omega⟩) ≠
            c₀.y (g.coordPerm.symm ⟨d - 1, by omega⟩) ∧
          (((∃ j, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ c₀.a j ≠ c₀.b j) ∧
            (∃ j, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ c₀.a j ≠ c₀.x j) ∧
            (∃ j, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ c₀.a j ≠ c₀.y j)) ∨
           ((∃ j, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ c₀.b j ≠ c₀.a j) ∧
            (∃ j, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ c₀.b j ≠ c₀.x j) ∧
            (∃ j, j ≠ g.coordPerm.symm ⟨d - 1, by omega⟩ ∧ c₀.b j ≠ c₀.y j))) := by
        rcases hrow with ⟨r1, r2, r3, r4, p1, p2, p3⟩ | ⟨r1, r2, r3, r4, p1, p2, p3⟩
        · exact ⟨r1, r2, r3, r4, Or.inl ⟨p1, p2, p3⟩⟩
        · exact ⟨r1, r2, r3, r4, Or.inr ⟨p1, p2, p3⟩⟩
      let j₁ := g.coordPerm.symm ⟨k₁.1, by have := k₁.isLt; omega⟩
      let j₂ := g.coordPerm.symm ⟨k₂.1, by have := k₂.isLt; omega⟩
      have hj12 : j₁ ≠ j₂ := by
        apply g.coordPerm.symm.injective.ne
        intro h
        exact hk12 (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2,
        j₁, j₂, hj12, prefix_coord_ne_last g hd k₁, prefix_coord_ne_last g hd k₂, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, CubeSym.applyConfig_a,
        CubeSym.applyConfig_b, CubeSym.applyConfig_x, CubeSym.applyConfig_y] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inl ⟨(prefix_apply_eq_iff g k₁ _ _).mp h1, (prefix_apply_eq_iff g k₂ _ _).mp h2⟩
      · exact Or.inr (Or.inl ⟨(prefix_apply_eq_iff g k₁ _ _).mp h1,
          (prefix_apply_eq_iff g k₂ _ _).mp h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(prefix_apply_eq_iff g k₁ _ _).mp h1,
          (prefix_apply_eq_iff g k₂ _ _).mp h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(prefix_apply_eq_iff g k₁ _ _).mp h1,
          (prefix_apply_eq_iff g k₂ _ _).mp h2⟩))
    · rcases hcan with ⟨htc, k, hk⟩
      obtain ⟨hd, hcore⟩ := isTypeCanon_applyConfig_to_core 2 g c₀ htc
      refine ⟨g.coordPerm.symm ⟨d - 1, by omega⟩, sw, ?_⟩
      dsimp only
      rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq]
      rcases hcore with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3, g.coordPerm.symm ⟨k.1, by have := k.isLt; omega⟩,
        prefix_coord_ne_last g hd k, ?_⟩
      simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
        CubeSym.applyConfig_y, prefix_apply_eq_iff] at hk
      exact hk
    · rcases hcan with ⟨htc, k, hk⟩
      obtain ⟨hd, hcore⟩ := isTypeCanon_applyConfig_to_core 3 g c₀ htc
      refine ⟨g.coordPerm.symm ⟨d - 1, by omega⟩, sw, ?_⟩
      dsimp only
      rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq]
      rcases hcore with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7,
        g.coordPerm.symm ⟨k.1, by have := k.isLt; omega⟩, prefix_coord_ne_last g hd k, ?_⟩
      simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
        CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff,
        prefix_apply_eq_iff] at hk
      exact hk
  · rintro ⟨i, sw, hsplit⟩
    have hd : 0 < d := Fin.pos i
    let c₀ := if sw then c.swapXY else c
    have ha_eq : c₀.a = c.a := by cases sw <;> simp [c₀]
    have hb_eq : c₀.b = c.b := by cases sw <;> simp [c₀]
    have hx_eq : c₀.x = if sw then c.y else c.x := by cases sw <;> simp [c₀]
    have hy_eq : c₀.y = if sw then c.x else c.y := by cases sw <;> simp [c₀]
    dsimp only at hsplit
    rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq] at hsplit
    fin_cases p
    · rcases hsplit with ⟨h1, h2, h3, h4, h5, h6, h7, j, hj, hmem⟩
      obtain ⟨π, htc⟩ := splitSym_isTypeCanon_of_core 0 i c₀ ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨(splitSym hd i π).applyConfig c₀,
        symEquiv_def.mpr ⟨splitSym hd i π, sw, rfl⟩, htc,
        ⟨((splitSym hd i π).coordPerm j).1, splitSym_coordPerm_lt hd i π hj⟩, ?_⟩
      simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
        CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff]
      simpa only [splitSym_prefix_eq hd i π hj] using hmem
    · rcases hsplit with ⟨hab, hax, hay, hxy, hpref, j₁, j₂, hj12, hj1, hj2, hpair⟩
      have htc_ex : ∃ π : Equiv.Perm (Fin 3),
          IsTypeCanon 1 ((splitSym hd i π).applyConfig c₀) ∨
            IsTypeCanon 4 ((splitSym hd i π).applyConfig c₀) := by
        rcases hpref with h1' | h4'
        · obtain ⟨π, htc⟩ := splitSym_isTypeCanon_of_core 1 i c₀ ⟨hab, hax, hay, hxy, h1'⟩
          exact ⟨π, Or.inl htc⟩
        · obtain ⟨π, htc⟩ := splitSym_isTypeCanon_of_core 4 i c₀ ⟨hab, hax, hay, hxy, h4'⟩
          exact ⟨π, Or.inr htc⟩
      obtain ⟨π, htc⟩ := htc_ex
      let g := splitSym hd i π
      let k₁ : Fin (d - 1) := ⟨(g.coordPerm j₁).1, splitSym_coordPerm_lt hd i π hj1⟩
      let k₂ : Fin (d - 1) := ⟨(g.coordPerm j₂).1, splitSym_coordPerm_lt hd i π hj2⟩
      have hk12 : k₁ ≠ k₂ := by
        intro h
        have hv : (g.coordPerm j₁).1 = (g.coordPerm j₂).1 :=
          congrArg (Fin.val : Fin (d - 1) → ℕ) h
        exact hj12 (g.coordPerm.injective (Fin.ext hv))
      refine ⟨g.applyConfig c₀, symEquiv_def.mpr ⟨g, sw, rfl⟩, htc, k₁, k₂, hk12, ?_⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(g.applyConfig c₀).a, by simp, (g.applyConfig c₀).x, by simp, ?_, ?_⟩
        · dsimp only [g, k₁]; simpa only [CubeSym.applyConfig_a, CubeSym.applyConfig_x,
            splitSym_prefix_eq hd i π hj1] using h1
        · dsimp only [g, k₂]; simpa only [CubeSym.applyConfig_a, CubeSym.applyConfig_x,
            splitSym_prefix_eq hd i π hj2] using h2
      · refine ⟨(g.applyConfig c₀).a, by simp, (g.applyConfig c₀).y, by simp, ?_, ?_⟩
        · dsimp only [g, k₁]; simpa only [CubeSym.applyConfig_a, CubeSym.applyConfig_y,
            splitSym_prefix_eq hd i π hj1] using h1
        · dsimp only [g, k₂]; simpa only [CubeSym.applyConfig_a, CubeSym.applyConfig_y,
            splitSym_prefix_eq hd i π hj2] using h2
      · refine ⟨(g.applyConfig c₀).b, by simp, (g.applyConfig c₀).x, by simp, ?_, ?_⟩
        · dsimp only [g, k₁]; simpa only [CubeSym.applyConfig_b, CubeSym.applyConfig_x,
            splitSym_prefix_eq hd i π hj1] using h1
        · dsimp only [g, k₂]; simpa only [CubeSym.applyConfig_b, CubeSym.applyConfig_x,
            splitSym_prefix_eq hd i π hj2] using h2
      · refine ⟨(g.applyConfig c₀).b, by simp, (g.applyConfig c₀).y, by simp, ?_, ?_⟩
        · dsimp only [g, k₁]; simpa only [CubeSym.applyConfig_b, CubeSym.applyConfig_y,
            splitSym_prefix_eq hd i π hj1] using h1
        · dsimp only [g, k₂]; simpa only [CubeSym.applyConfig_b, CubeSym.applyConfig_y,
            splitSym_prefix_eq hd i π hj2] using h2
    · rcases hsplit with ⟨h1, h2, h3, j, hj, hmem⟩
      obtain ⟨π, htc⟩ := splitSym_isTypeCanon_of_core 2 i c₀ ⟨h1, h2, h3⟩
      refine ⟨(splitSym hd i π).applyConfig c₀,
        symEquiv_def.mpr ⟨splitSym hd i π, sw, rfl⟩, htc,
        ⟨((splitSym hd i π).coordPerm j).1, splitSym_coordPerm_lt hd i π hj⟩, ?_⟩
      simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
        CubeSym.applyConfig_y]
      simpa only [splitSym_prefix_eq hd i π hj] using hmem
    · rcases hsplit with ⟨h1, h2, h3, h4, h5, h6, h7, j, hj, hmem⟩
      obtain ⟨π, htc⟩ := splitSym_isTypeCanon_of_core 3 i c₀ ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨(splitSym hd i π).applyConfig c₀,
        symEquiv_def.mpr ⟨splitSym hd i π, sw, rfl⟩, htc,
        ⟨((splitSym hd i π).coordPerm j).1, splitSym_coordPerm_lt hd i π hj⟩, ?_⟩
      simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
        CubeSym.applyConfig_y, Set.mem_insert_iff, Set.mem_singleton_iff]
      simpa only [splitSym_prefix_eq hd i π hj] using hmem

theorem isType_swapAB_0_3 {d : ℕ} (c : Config d) : IsType 0 c ↔ IsType 3 c.swapAB := by
  rw [isType_iff_exists_split, isType_iff_exists_split]
  constructor
  · rintro ⟨i, sw, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨i, sw, ?_⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y]
    exact ⟨h1, h2.symm, h4, h3, h5, h6, h7⟩
  · rintro ⟨i, sw, h⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨i, sw, h1, h2.symm, h4, h3, h5, h6, h7⟩

theorem isType_swapAB_1_4 {d : ℕ} (c : Config d) : IsType 1 c ↔ IsType 4 c.swapAB := by
  rw [isType_iff_exists_split, isType_iff_exists_split]
  constructor
  · rintro ⟨i, sw, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨i, sw, ?_⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y]
    exact ⟨h1.symm, h1 ▸ h2, h1 ▸ h3, h4, h5, h6, h7⟩
  · rintro ⟨i, sw, h⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨i, sw, h1.symm, h1 ▸ h2, h1 ▸ h3, h4, h5, h6, h7⟩

theorem isType_swapAB_2 {d : ℕ} (c : Config d) : IsType 2 c ↔ IsType 2 c.swapAB := by
  rw [isType_iff_exists_split, isType_iff_exists_split]
  constructor <;> rintro ⟨i, sw, h⟩ <;> refine ⟨i, !sw, ?_⟩ <;> cases sw <;>
    simpa [ne_comm, eq_comm, and_comm, and_left_comm, and_assoc] using h

theorem isPhi_swapAB_0_3 {d : ℕ} (c : Config d) : IsPhi 0 c ↔ IsPhi 3 c.swapAB := by
  rw [isPhi_iff_exists_split, isPhi_iff_exists_split]
  constructor
  · rintro ⟨i, sw, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨i, sw, ?_⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y]
    exact ⟨h1, h2.symm, h4, h3, h5, h6, h7, h8⟩
  · rintro ⟨i, sw, h⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨i, sw, h1, h2.symm, h4, h3, h5, h6, h7, h8⟩

theorem isPhi_swapAB_1 {d : ℕ} (c : Config d) : IsPhi 1 c ↔ IsPhi 1 c.swapAB := by
  rw [isPhi_iff_exists_split, isPhi_iff_exists_split]
  constructor
  · rintro ⟨i, sw, hab, hax, hay, hxy, hpref, j₁, j₂, hj12, hj1, hj2, hpair⟩
    refine ⟨i, sw, ?_⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y]
    refine ⟨hab.symm, hab ▸ hax, hab ▸ hay, hxy, hpref.symm, j₁, j₂, hj12, hj1, hj2, ?_⟩
    rcases hpair with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro ⟨i, sw, h⟩
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y] at h
    rcases h with ⟨hba, hbx, hby, hxy, hpref, j₁, j₂, hj12, hj1, hj2, hpair⟩
    refine ⟨i, sw, hba.symm, hba ▸ hbx, hba ▸ hby, hxy, hpref.symm, j₁, j₂, hj12, hj1, hj2, ?_⟩
    rcases hpair with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem isPhi_swapAB_2 {d : ℕ} (c : Config d) : IsPhi 2 c ↔ IsPhi 2 c.swapAB := by
  rw [isPhi_iff_exists_split, isPhi_iff_exists_split]
  constructor <;> rintro ⟨i, sw, h⟩ <;> refine ⟨i, !sw, ?_⟩ <;> cases sw <;>
    simpa [ne_comm, eq_comm, or_comm, and_comm, and_left_comm, and_assoc] using h

theorem isPhi_swapAB {d : ℕ} (c : Config d) :
    (IsPhi 0 c ↔ IsPhi 3 c.swapAB) ∧
      (IsPhi 1 c ↔ IsPhi 1 c.swapAB) ∧
      (IsPhi 2 c ↔ IsPhi 2 c.swapAB) :=
  ⟨isPhi_swapAB_0_3 c, isPhi_swapAB_1 c, isPhi_swapAB_2 c⟩

end SplitAndSymmetries

end Papers.arxiv_2406_00401
