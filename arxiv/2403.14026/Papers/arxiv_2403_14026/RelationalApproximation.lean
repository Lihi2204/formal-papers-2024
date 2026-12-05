module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem Conradie, Krishna Manoorkar,
   Alessandra Palmigiano, Mattia Panettiere, "Modal reduction principles: a parametric shift to
   graphs", arXiv:2403.14026, https://arxiv.org/abs/2403.14026. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Order.Concept

/-!
# Relational Brackets, Approximation Spaces, and Crisp Modal Logic

Sections 2.1–2.2 of Willem Conradie, Krishna Manoorkar, Alessandra Palmigiano, and Mattia
Panettiere, *"Modal reduction principles: a parametric shift to graphs"* (`arXiv:2403.14026v1`).

## Main declarations

- `Papers.arxiv_2403_14026.relModalDia`, `Papers.arxiv_2403_14026.relModalBox`: semantic
  diamond $\langle T \rangle W = T^{-1}[W]$ and box $[T] W = (T^{-1}[W^c])^c$ operators of a
  binary relation $T \subseteq U \times V$.
- `Papers.arxiv_2403_14026.roundUpper`, `Papers.arxiv_2403_14026.roundLower`,
  `Papers.arxiv_2403_14026.sqUpper`, `Papers.arxiv_2403_14026.sqLower`: relational polarities
  $T^{(1)}$, $T^{(0)}$, $T^{[1]}$, and $T^{[0]}$ together with their contravariant Galois
  adjunctions, closure/triple laws, union-to-intersection laws, and modal operator bridges.
- `Papers.arxiv_2403_14026.pawlakUpper`, `Papers.arxiv_2403_14026.pawlakLower`,
  `Papers.arxiv_2403_14026.PawlakRoughSet`: Pawlak upper and lower approximations and rough set
  pairs $(\underline{Z}, \overline{Z})$, their collapse to $([R] Z, \langle R \rangle Z)$ on
  equivalence relations, and $\mathrm{S5}$ frame validity.
- Crisp Sahlqvist frame correspondences characterizing serial, reflexive, symmetric, transitive,
  and Euclidean generalized approximation spaces $(S, R)$.

## Source correspondence

- `MRP_graph.tex`, §2.1 (`\label{ssec:notation}`, `eq:def round square brackets`,
  `lemma: basic`, `lemma:properties of square bracket superscript`): `relModalDia`, `relModalBox`,
  `relModalBox_eq_core`, `gc_relModalDia_relModalBox_inv`, `roundUpper`, `roundLower`, `sqUpper`,
  `sqLower`, `sqUpper_eq_roundUpper_compl`, `sqLower_eq_roundLower_compl`, `id_sqLower`,
  `id_sqUpper`, `roundUpper_anti`, `roundLower_anti`, `subset_roundLower_iff_subset_roundUpper`,
  `subset_roundLower_roundUpper`, `subset_roundUpper_roundLower`,
  `roundUpper_roundLower_roundUpper`, `roundLower_roundUpper_roundLower`, `roundLower_sUnion`,
  `roundUpper_sUnion`, `sqUpper_anti`, `sqLower_anti`, `subset_sqLower_iff_subset_sqUpper`,
  `subset_sqLower_sqUpper`, `subset_sqUpper_sqLower`, `sqUpper_sqLower_sqUpper`,
  `sqLower_sqUpper_sqLower`, `sqLower_sUnion`, `sqUpper_sUnion`,
  `sqLower_compl_eq_compl_preimage_compl`, `sqLower_compl_eq_relModalBox`,
  `compl_sqLower_eq_preimage`, `compl_sqLower_eq_relModalDia`.
- `MRP_graph.tex`, §2.2 (`\label{ssec:approx spaces}`, `def: gen approx space`,
  `prop:crisp Sahlqvist`): `pawlakUpper`, `pawlakLower`, `PawlakRoughSet`,
  `pawlakUpper_eq_relModalDia`, `pawlakLower_eq_relModalBox`,
  `pawlakRoughSet_eq_relModalBox_relModalDia`, `relModalDia_eq_biUnion_preimage_singleton`,
  `relModalBox_eq_setOf_image_singleton_subset`, `truthSet_box_eq_relModalBox`,
  `truthSet_dia_eq_relModalDia`, `validOnFrame_s5_of_equiv`,
  `validOnFrame_box_imp_dia_var_iff_isSerial`, `forall_validOnFrame_box_imp_dia_iff_isSerial`,
  `validOnFrame_box_imp_var_iff_isRefl`, `forall_validOnFrame_box_imp_iff_isRefl`,
  `validOnFrame_var_imp_box_dia_iff_isSymm`, `forall_validOnFrame_imp_box_dia_iff_isSymm`,
  `validOnFrame_box_imp_box_box_var_iff_isTrans`,
  `forall_validOnFrame_box_imp_box_box_iff_isTrans`,
  `validOnFrame_dia_imp_box_dia_var_iff_isEuclidean`,
  `forall_validOnFrame_dia_imp_box_dia_iff_isEuclidean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14026

section RelationalOperators
variable {U V : Type*}

/-- Semantic diamond operator $\langle T \rangle W := T^{-1}[W]$ of a binary relation
$T \subseteq U \times V$. -/
def relModalDia (T : SetRel U V) (W : Set V) : Set U := T.preimage W

lemma relModalDia_def (T : SetRel U V) (W : Set V) : relModalDia T W = T.preimage W := rfl

@[simp, grind =]
theorem mem_relModalDia_iff {T : SetRel U V} {W : Set V} {u : U} :
    u ∈ relModalDia T W ↔ ∃ v ∈ W, (u, v) ∈ T := Iff.rfl

/-- Semantic box operator $[T] W := (T^{-1}[W^c])^c$ of a binary relation
$T \subseteq U \times V$. -/
def relModalBox (T : SetRel U V) (W : Set V) : Set U := (T.preimage Wᶜ)ᶜ

lemma relModalBox_def (T : SetRel U V) (W : Set V) : relModalBox T W = (T.preimage Wᶜ)ᶜ := rfl

@[simp, grind =]
theorem mem_relModalBox_iff {T : SetRel U V} {W : Set V} {u : U} :
    u ∈ relModalBox T W ↔ ∀ v : V, (u, v) ∈ T → v ∈ W := by
  classical simp only [relModalBox_def, Set.mem_compl_iff, SetRel.mem_preimage, not_exists,
    not_and]
  exact ⟨fun h v huv ↦ by_contra fun hv ↦ h v hv huv, fun h v hv huv ↦ hv (h v huv)⟩

/-- Agreement of the semantic box operator $[T] W$ with the relational core `T.core W`. -/
theorem relModalBox_eq_core (T : SetRel U V) (W : Set V) : relModalBox T W = T.core W := by
  ext u; simp [SetRel.mem_core]

@[simp]
theorem relModalDia_empty (T : SetRel U V) : relModalDia T ∅ = ∅ := T.preimage_empty_right

/-- Distributivity of $\langle T \rangle$ over binary unions. -/
theorem relModalDia_union (T : SetRel U V) (W₁ W₂ : Set V) :
    relModalDia T (W₁ ∪ W₂) = relModalDia T W₁ ∪ relModalDia T W₂ := T.preimage_union W₁ W₂

/-- Distributivity of $\langle T \rangle$ over arbitrary indexed unions. -/
theorem relModalDia_iUnion {ι : Sort*} (T : SetRel U V) (f : ι → Set V) :
    relModalDia T (⋃ i, f i) = ⋃ i, relModalDia T (f i) := T.preimage_iUnion f

@[simp]
theorem relModalBox_univ (T : SetRel U V) : relModalBox T Set.univ = Set.univ := by
  rw [relModalBox_eq_core, SetRel.core_univ]

/-- Distributivity of $[T]$ over binary intersections. -/
theorem relModalBox_inter (T : SetRel U V) (W₁ W₂ : Set V) :
    relModalBox T (W₁ ∩ W₂) = relModalBox T W₁ ∩ relModalBox T W₂ := by
  simp only [relModalBox_eq_core, SetRel.core_inter]

/-- Distributivity of $[T]$ over arbitrary indexed intersections. -/
theorem relModalBox_iInter {ι : Sort*} (T : SetRel U V) (f : ι → Set V) :
    relModalBox T (⋂ i, f i) = ⋂ i, relModalBox T (f i) := by
  ext u; simp only [mem_relModalBox_iff, Set.mem_iInter]
  exact ⟨fun h i v huv ↦ h v huv i, fun h v huv i ↦ h i v huv⟩

/-- Monotonicity of the semantic diamond operator $\langle T \rangle$. -/
theorem relModalDia_mono (T : SetRel U V) : Monotone (relModalDia T) := T.preimage_mono

/-- Monotonicity of the semantic box operator $[T]$. -/
theorem relModalBox_mono (T : SetRel U V) : Monotone (relModalBox T) :=
  fun _ _ h _ hu ↦ mem_relModalBox_iff.mpr fun v huv ↦ h (mem_relModalBox_iff.mp hu v huv)

/-- Covariant Galois adjunction $\langle T \rangle W \subseteq X \iff W \subseteq [T^{-1}] X$. -/
theorem gc_relModalDia_relModalBox_inv (T : SetRel U V) :
    GaloisConnection (relModalDia T) (relModalBox T.inv) := by
  intro W X; simp only [Set.subset_def, mem_relModalDia_iff, mem_relModalBox_iff, SetRel.mem_inv]
  exact ⟨fun h v hv u huv ↦ h u ⟨v, hv, huv⟩, fun h u ⟨v, hv, huv⟩ ↦ h v hv u huv⟩

/-- Round upper polar $T^{(1)}[X] := \{v \in V \mid \forall u \in X,\, (u, v) \in T\}$. -/
def roundUpper (T : SetRel U V) (X : Set U) : Set V := upperPolar (fun u v ↦ (u, v) ∈ T) X
/-- Round lower polar $T^{(0)}[Y] := \{u \in U \mid \forall v \in Y,\, (u, v) \in T\}$. -/
def roundLower (T : SetRel U V) (Y : Set V) : Set U := lowerPolar (fun u v ↦ (u, v) ∈ T) Y
/-- Square upper polar $T^{[1]}[X] := \{v \in V \mid \forall u \in X,\, (u, v) \notin T\}$. -/
def sqUpper (T : SetRel U V) (X : Set U) : Set V := upperPolar (fun u v ↦ (u, v) ∉ T) X
/-- Square lower polar $T^{[0]}[Y] := \{u \in U \mid \forall v \in Y,\, (u, v) \notin T\}$. -/
def sqLower (T : SetRel U V) (Y : Set V) : Set U := lowerPolar (fun u v ↦ (u, v) ∉ T) Y

lemma roundUpper_def (T : SetRel U V) (X : Set U) :
    roundUpper T X = upperPolar (fun u v ↦ (u, v) ∈ T) X := rfl
lemma roundLower_def (T : SetRel U V) (Y : Set V) :
    roundLower T Y = lowerPolar (fun u v ↦ (u, v) ∈ T) Y := rfl
lemma sqUpper_def (T : SetRel U V) (X : Set U) :
    sqUpper T X = upperPolar (fun u v ↦ (u, v) ∉ T) X := rfl
lemma sqLower_def (T : SetRel U V) (Y : Set V) :
    sqLower T Y = lowerPolar (fun u v ↦ (u, v) ∉ T) Y := rfl

@[simp, grind =] theorem mem_roundUpper_iff {T : SetRel U V} {X : Set U} {v : V} :
    v ∈ roundUpper T X ↔ ∀ u ∈ X, (u, v) ∈ T := ⟨fun h _ hu ↦ h hu, fun h _ hu ↦ h _ hu⟩
@[simp, grind =] theorem mem_roundLower_iff {T : SetRel U V} {Y : Set V} {u : U} :
    u ∈ roundLower T Y ↔ ∀ v ∈ Y, (u, v) ∈ T := ⟨fun h _ hv ↦ h hv, fun h _ hv ↦ h _ hv⟩
@[simp, grind =] theorem mem_sqUpper_iff {T : SetRel U V} {X : Set U} {v : V} :
    v ∈ sqUpper T X ↔ ∀ u ∈ X, (u, v) ∉ T := ⟨fun h _ hu ↦ h hu, fun h _ hu ↦ h _ hu⟩
@[simp, grind =] theorem mem_sqLower_iff {T : SetRel U V} {Y : Set V} {u : U} :
    u ∈ sqLower T Y ↔ ∀ v ∈ Y, (u, v) ∉ T := ⟨fun h _ hv ↦ h hv, fun h _ hv ↦ h _ hv⟩

/-- Singleton membership characterization $v \in T^{(1)}[\{u\}] \iff (u, v) \in T$. -/
theorem mem_roundUpper_singleton {T : SetRel U V} {u : U} {v : V} :
    v ∈ roundUpper T {u} ↔ (u, v) ∈ T := mem_upperPolar_singleton _
/-- Singleton membership characterization $u \in T^{(0)}[\{v\}] \iff (u, v) \in T$. -/
theorem mem_roundLower_singleton {T : SetRel U V} {v : V} {u : U} :
    u ∈ roundLower T {v} ↔ (u, v) ∈ T := mem_lowerPolar_singleton _
/-- Singleton membership characterization $v \in T^{[1]}[\{u\}] \iff (u, v) \notin T$. -/
theorem mem_sqUpper_singleton {T : SetRel U V} {u : U} {v : V} :
    v ∈ sqUpper T {u} ↔ (u, v) ∉ T := mem_upperPolar_singleton _
/-- Singleton membership characterization $u \in T^{[0]}[\{v\}] \iff (u, v) \notin T$. -/
theorem mem_sqLower_singleton {T : SetRel U V} {v : V} {u : U} :
    u ∈ sqLower T {v} ↔ (u, v) ∉ T := mem_lowerPolar_singleton _

@[simp] theorem roundUpper_empty (T : SetRel U V) : roundUpper T ∅ = Set.univ := upperPolar_empty _
@[simp] theorem roundLower_empty (T : SetRel U V) : roundLower T ∅ = Set.univ := lowerPolar_empty _
@[simp] theorem sqUpper_empty (T : SetRel U V) : sqUpper T ∅ = Set.univ := upperPolar_empty _
@[simp] theorem sqLower_empty (T : SetRel U V) : sqLower T ∅ = Set.univ := lowerPolar_empty _

/-- Converse relation bridge $(T^{-1})^{(0)}[X] = T^{(1)}[X]$. -/
theorem roundLower_inv_eq_roundUpper (T : SetRel U V) (X : Set U) :
    roundLower T.inv X = roundUpper T X := rfl
/-- Converse relation bridge $(T^{-1})^{(1)}[Y] = T^{(0)}[Y]$. -/
theorem roundUpper_inv_eq_roundLower (T : SetRel U V) (Y : Set V) :
    roundUpper T.inv Y = roundLower T Y := rfl
/-- Converse relation bridge $(T^{-1})^{[0]}[X] = T^{[1]}[X]$. -/
theorem sqLower_inv_eq_sqUpper (T : SetRel U V) (X : Set U) :
    sqLower T.inv X = sqUpper T X := rfl
/-- Converse relation bridge $(T^{-1})^{[1]}[Y] = T^{[0]}[Y]$. -/
theorem sqUpper_inv_eq_sqLower (T : SetRel U V) (Y : Set V) :
    sqUpper T.inv Y = sqLower T Y := rfl
/-- Complement relation bridge $(T^c)^{(1)}[X] = T^{[1]}[X]$. -/
theorem sqUpper_eq_roundUpper_compl (T : SetRel U V) (X : Set U) :
    roundUpper (Tᶜ : SetRel U V) X = sqUpper T X := rfl
/-- Complement relation bridge $(T^c)^{(0)}[Y] = T^{[0]}[Y]$. -/
theorem sqLower_eq_roundLower_compl (T : SetRel U V) (Y : Set V) :
    roundLower (Tᶜ : SetRel U V) Y = sqLower T Y := rfl
/-- Identity specialization $\Delta_U^{[0]}[Y] = Y^c$. -/
theorem id_sqLower (Y : Set U) : sqLower (SetRel.id : SetRel U U) Y = Yᶜ := by
  ext u; simp only [mem_sqLower_iff, SetRel.mem_id, Set.mem_compl_iff]
  exact ⟨fun h hu ↦ h u hu rfl, fun hu v hv huv ↦ hu (huv ▸ hv)⟩
/-- Identity specialization $\Delta_U^{[1]}[X] = X^c$. -/
theorem id_sqUpper (X : Set U) : sqUpper (SetRel.id : SetRel U U) X = Xᶜ := by
  ext u; simp only [mem_sqUpper_iff, SetRel.mem_id, Set.mem_compl_iff]
  exact ⟨fun h hu ↦ h u hu rfl, fun hu v hv hvu ↦ hu (hvu ▸ hv)⟩

/-- Antitonicity of $T^{(1)}$: $X_1 \subseteq X_2$ implies $T^{(1)}[X_2] \subseteq T^{(1)}[X_1]$. -/
theorem roundUpper_anti {T : SetRel U V} {X₁ X₂ : Set U} (h : X₁ ⊆ X₂) :
    roundUpper T X₂ ⊆ roundUpper T X₁ := upperPolar_anti _ h
/-- Antitonicity of $T^{(0)}$: $Y_1 \subseteq Y_2$ implies $T^{(0)}[Y_2] \subseteq T^{(0)}[Y_1]$. -/
theorem roundLower_anti {T : SetRel U V} {Y₁ Y₂ : Set V} (h : Y₁ ⊆ Y₂) :
    roundLower T Y₂ ⊆ roundLower T Y₁ := lowerPolar_anti _ h
/-- Antitonicity of $T^{[1]}$: $X_1 \subseteq X_2$ implies $T^{[1]}[X_2] \subseteq T^{[1]}[X_1]$. -/
theorem sqUpper_anti {T : SetRel U V} {X₁ X₂ : Set U} (h : X₁ ⊆ X₂) :
    sqUpper T X₂ ⊆ sqUpper T X₁ := upperPolar_anti _ h
/-- Antitonicity of $T^{[0]}$: $Y_1 \subseteq Y_2$ implies $T^{[0]}[Y_2] \subseteq T^{[0]}[Y_1]$. -/
theorem sqLower_anti {T : SetRel U V} {Y₁ Y₂ : Set V} (h : Y₁ ⊆ Y₂) :
    sqLower T Y₂ ⊆ sqLower T Y₁ := lowerPolar_anti _ h

/-- Contravariant Galois adjunction $X \subseteq T^{(0)}[Y] \iff Y \subseteq T^{(1)}[X]$. -/
theorem subset_roundLower_iff_subset_roundUpper {T : SetRel U V} {X : Set U} {Y : Set V} :
    X ⊆ roundLower T Y ↔ Y ⊆ roundUpper T X := subset_upperPolar_iff_subset_lowerPolar.symm

/-- Contravariant Galois adjunction $X \subseteq T^{[0]}[Y] \iff Y \subseteq T^{[1]}[X]$. -/
theorem subset_sqLower_iff_subset_sqUpper {T : SetRel U V} {X : Set U} {Y : Set V} :
    X ⊆ sqLower T Y ↔ Y ⊆ sqUpper T X := subset_upperPolar_iff_subset_lowerPolar.symm

/-- Extensive closure property $X \subseteq T^{(0)}[T^{(1)}[X]]$. -/
theorem subset_roundLower_roundUpper (T : SetRel U V) (X : Set U) :
    X ⊆ roundLower T (roundUpper T X) := subset_lowerPolar_upperPolar _ X

/-- Extensive closure property $Y \subseteq T^{(1)}[T^{(0)}[Y]]$. -/
theorem subset_roundUpper_roundLower (T : SetRel U V) (Y : Set V) :
    Y ⊆ roundUpper T (roundLower T Y) := subset_upperPolar_lowerPolar _ Y

/-- Extensive closure property $X \subseteq T^{[0]}[T^{[1]}[X]]$. -/
theorem subset_sqLower_sqUpper (T : SetRel U V) (X : Set U) :
    X ⊆ sqLower T (sqUpper T X) := subset_lowerPolar_upperPolar _ X

/-- Extensive closure property $Y \subseteq T^{[1]}[T^{[0]}[Y]]$. -/
theorem subset_sqUpper_sqLower (T : SetRel U V) (Y : Set V) :
    Y ⊆ sqUpper T (sqLower T Y) := subset_upperPolar_lowerPolar _ Y

@[simp]
theorem roundUpper_roundLower_roundUpper (T : SetRel U V) (X : Set U) :
    roundUpper T (roundLower T (roundUpper T X)) = roundUpper T X :=
  upperPolar_lowerPolar_upperPolar _ X

@[simp]
theorem roundLower_roundUpper_roundLower (T : SetRel U V) (Y : Set V) :
    roundLower T (roundUpper T (roundLower T Y)) = roundLower T Y :=
  lowerPolar_upperPolar_lowerPolar _ Y

@[simp]
theorem sqUpper_sqLower_sqUpper (T : SetRel U V) (X : Set U) :
    sqUpper T (sqLower T (sqUpper T X)) = sqUpper T X := upperPolar_lowerPolar_upperPolar _ X

@[simp]
theorem sqLower_sqUpper_sqLower (T : SetRel U V) (Y : Set V) :
    sqLower T (sqUpper T (sqLower T Y)) = sqLower T Y := lowerPolar_upperPolar_lowerPolar _ Y

/-- Complete union-to-intersection law
$T^{(0)}[\bigcup \mathcal{V}] = \bigcap_{V' \in \mathcal{V}} T^{(0)}[V']$. -/
theorem roundLower_sUnion (T : SetRel U V) (𝒱 : Set (Set V)) :
    roundLower T (⋃₀ 𝒱) = ⋂ V' ∈ 𝒱, roundLower T V' := by
  rw [Set.sUnion_eq_biUnion]; simp only [roundLower_def, lowerPolar_iUnion]

/-- Complete union-to-intersection law
$T^{(1)}[\bigcup \mathcal{U}] = \bigcap_{U' \in \mathcal{U}} T^{(1)}[U']$. -/
theorem roundUpper_sUnion (T : SetRel U V) (𝒰 : Set (Set U)) :
    roundUpper T (⋃₀ 𝒰) = ⋂ U' ∈ 𝒰, roundUpper T U' := by
  rw [Set.sUnion_eq_biUnion]; simp only [roundUpper_def, upperPolar_iUnion]

/-- Indexed union-to-intersection law for $T^{(0)}$. -/
theorem roundLower_iUnion {ι : Sort*} (T : SetRel U V) (f : ι → Set V) :
    roundLower T (⋃ i, f i) = ⋂ i, roundLower T (f i) := lowerPolar_iUnion _ f

/-- Indexed union-to-intersection law for $T^{(1)}$. -/
theorem roundUpper_iUnion {ι : Sort*} (T : SetRel U V) (f : ι → Set U) :
    roundUpper T (⋃ i, f i) = ⋂ i, roundUpper T (f i) := upperPolar_iUnion _ f

/-- Complete union-to-intersection law
$T^{[0]}[\bigcup \mathcal{V}] = \bigcap_{V' \in \mathcal{V}} T^{[0]}[V']$. -/
theorem sqLower_sUnion (T : SetRel U V) (𝒱 : Set (Set V)) :
    sqLower T (⋃₀ 𝒱) = ⋂ V' ∈ 𝒱, sqLower T V' := by
  rw [Set.sUnion_eq_biUnion]; simp only [sqLower_def, lowerPolar_iUnion]

/-- Complete union-to-intersection law
$T^{[1]}[\bigcup \mathcal{U}] = \bigcap_{U' \in \mathcal{U}} T^{[1]}[U']$. -/
theorem sqUpper_sUnion (T : SetRel U V) (𝒰 : Set (Set U)) :
    sqUpper T (⋃₀ 𝒰) = ⋂ U' ∈ 𝒰, sqUpper T U' := by
  rw [Set.sUnion_eq_biUnion]; simp only [sqUpper_def, upperPolar_iUnion]

/-- Indexed union-to-intersection law for $T^{[0]}$. -/
theorem sqLower_iUnion {ι : Sort*} (T : SetRel U V) (f : ι → Set V) :
    sqLower T (⋃ i, f i) = ⋂ i, sqLower T (f i) := lowerPolar_iUnion _ f

/-- Indexed union-to-intersection law for $T^{[1]}$. -/
theorem sqUpper_iUnion {ι : Sort*} (T : SetRel U V) (f : ι → Set U) :
    sqUpper T (⋃ i, f i) = ⋂ i, sqUpper T (f i) := upperPolar_iUnion _ f

/-- Representation $T^{[0]}[W^c] = (T^{-1}[W^c])^c$ of the square lower polar on complements. -/
theorem sqLower_compl_eq_compl_preimage_compl (T : SetRel U V) (W : Set V) :
    sqLower T Wᶜ = (T.preimage Wᶜ)ᶜ := by ext u; simp [SetRel.mem_preimage]

/-- Representation $T^{[0]}[W^c] = [T] W$ expressing the semantic box operator via $T^{[0]}$. -/
theorem sqLower_compl_eq_relModalBox (T : SetRel U V) (W : Set V) :
    sqLower T Wᶜ = relModalBox T W := sqLower_compl_eq_compl_preimage_compl T W

/-- Representation $(T^{[0]}[W])^c = T^{-1}[W]$ of the relational preimage via $T^{[0]}$. -/
theorem compl_sqLower_eq_preimage (T : SetRel U V) (W : Set V) :
    (sqLower T W)ᶜ = T.preimage W := by ext u; classical simp [SetRel.mem_preimage]

/-- Representation $(T^{[0]}[W])^c = \langle T \rangle W$ expressing the semantic diamond operator
via $T^{[0]}$. -/
theorem compl_sqLower_eq_relModalDia (T : SetRel U V) (W : Set V) :
    (sqLower T W)ᶜ = relModalDia T W := compl_sqLower_eq_preimage T W

end RelationalOperators

section ApproximationSpaces
variable {S : Type*}

/-- Pawlak upper approximation $\overline{Z} := \bigcup \{R[\{z\}] \mid z \in Z\}$. -/
def pawlakUpper (R : SetRel S S) (Z : Set S) : Set S := ⋃ z ∈ Z, R.image {z}

/-- Pawlak lower approximation
$\underline{Z} := \bigcup \{R[\{z\}] \mid z \in Z \land R[\{z\}] \subseteq Z\}$. -/
def pawlakLower (R : SetRel S S) (Z : Set S) : Set S :=
  ⋃ z ∈ {z ∈ Z | R.image {z} ⊆ Z}, R.image {z}

/-- Pawlak rough set pair $(\underline{Z}, \overline{Z})$ associated with $Z \subseteq S$. -/
def PawlakRoughSet (R : SetRel S S) (Z : Set S) : Set S × Set S :=
  (pawlakLower R Z, pawlakUpper R Z)

lemma pawlakUpper_def (R : SetRel S S) (Z : Set S) :
    pawlakUpper R Z = ⋃ z ∈ Z, R.image {z} := rfl

lemma pawlakLower_def (R : SetRel S S) (Z : Set S) :
    pawlakLower R Z = ⋃ z ∈ {z ∈ Z | R.image {z} ⊆ Z}, R.image {z} := rfl

lemma pawlakRoughSet_def (R : SetRel S S) (Z : Set S) :
    PawlakRoughSet R Z = (pawlakLower R Z, pawlakUpper R Z) := rfl

@[simp, grind =]
theorem mem_pawlakUpper_iff {R : SetRel S S} {Z : Set S} {s : S} :
    s ∈ pawlakUpper R Z ↔ ∃ z ∈ Z, (z, s) ∈ R := by simp [pawlakUpper_def]

@[simp, grind =]
theorem mem_pawlakLower_iff {R : SetRel S S} {Z : Set S} {s : S} :
    s ∈ pawlakLower R Z ↔ ∃ z : S, (z ∈ Z ∧ R.image {z} ⊆ Z) ∧ (z, s) ∈ R := by
  simp [pawlakLower_def]

@[simp]
theorem pawlakRoughSet_fst (R : SetRel S S) (Z : Set S) :
    (PawlakRoughSet R Z).1 = pawlakLower R Z := rfl

@[simp]
theorem pawlakRoughSet_snd (R : SetRel S S) (Z : Set S) :
    (PawlakRoughSet R Z).2 = pawlakUpper R Z := rfl

/-- When $R$ is symmetric, the Pawlak upper approximation $\overline{Z}$ agrees with the semantic
diamond $\langle R \rangle Z$. -/
theorem pawlakUpper_eq_relModalDia (R : SetRel S S) [R.IsSymm] (Z : Set S) :
    pawlakUpper R Z = relModalDia R Z := by ext s; simp [R.comm]

/-- When $R$ is reflexive and transitive, the Pawlak lower approximation $\underline{Z}$ agrees
with the semantic box $[R] Z$. -/
theorem pawlakLower_eq_relModalBox (R : SetRel S S) [R.IsRefl] [R.IsTrans] (Z : Set S) :
    pawlakLower R Z = relModalBox R Z := by
  ext s; simp only [mem_pawlakLower_iff, mem_relModalBox_iff, Set.subset_def, SetRel.mem_image,
    Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨z, ⟨_, hz⟩, hzs⟩ u hsu ↦ hz u (R.trans hzs hsu),
    fun hs ↦ ⟨s, ⟨hs s (R.refl s), hs⟩, R.refl s⟩⟩

/-- When $R$ is an equivalence relation, the Pawlak rough set $(\underline{Z}, \overline{Z})$
equals $([R] Z, \langle R \rangle Z)$. -/
theorem pawlakRoughSet_eq_relModalBox_relModalDia (R : SetRel S S) [R.IsRefl] [R.IsSymm]
    [R.IsTrans] (Z : Set S) : PawlakRoughSet R Z = (relModalBox R Z, relModalDia R Z) :=
  Prod.ext (pawlakLower_eq_relModalBox R Z) (pawlakUpper_eq_relModalDia R Z)

/-- Generalized upper approximation identity
$\langle R \rangle Z = \bigcup \{R^{-1}[\{z\}] \mid z \in Z\}$. -/
theorem relModalDia_eq_biUnion_preimage_singleton (R : SetRel S S) (Z : Set S) :
    relModalDia R Z = ⋃ z ∈ Z, R.preimage {z} := by ext s; simp

/-- Generalized lower approximation identity $[R] Z = \{s \in S \mid R[\{s\}] \subseteq Z\}$. -/
theorem relModalBox_eq_setOf_image_singleton_subset (R : SetRel S S) (Z : Set S) :
    relModalBox R Z = {s : S | R.image {s} ⊆ Z} := by ext s; simp [Set.subset_def]

end ApproximationSpaces

section CrispApproximationModalLogic
variable {K S : Type*}

/-- Modal extension identity
$\llbracket \Box \varphi \rrbracket_{R, V} = [R] \llbracket \varphi \rrbracket_{R, V}$. -/
theorem truthSet_box_eq_relModalBox (R : SetRel S S) (V : K → Set S) (φ : ModalFormula K) :
    (ModalFormula.box φ).truthSet R V = relModalBox R (φ.truthSet R V) := by
  rw [ModalFormula.truthSet_box_eq_core, relModalBox_eq_core]

/-- Modal extension identity
$\llbracket \Diamond \varphi \rrbracket_{R, V} =
\langle R \rangle \llbracket \varphi \rrbracket_{R, V}$. -/
theorem truthSet_dia_eq_relModalDia (R : SetRel S S) (V : K → Set S) (φ : ModalFormula K) :
    (ModalFormula.dia φ).truthSet R V = relModalDia R (φ.truthSet R V) :=
  ModalFormula.truthSet_dia_eq_preimage R V φ

/-- Every Pawlak approximation space $(S, R)$ validates the three $\mathrm{S5}$ modal schemas
$\Box \varphi \to \varphi$, $\Box \varphi \to \Box\Box \varphi$, and
$\varphi \to \Box\Diamond \varphi$. -/
theorem validOnFrame_s5_of_equiv (R : SetRel S S) [R.IsRefl] [R.IsSymm] [R.IsTrans]
    (φ : ModalFormula K) : (φ.box.imp φ).ValidOnFrame R ∧
      (φ.box.imp φ.box.box).ValidOnFrame R ∧ (φ.imp φ.dia.box).ValidOnFrame R :=
  ⟨ModalFormula.validOnFrame_axiomT_of_isRefl R φ,
    ModalFormula.validOnFrame_axiomFour_of_isTrans R φ,
    ModalFormula.validOnFrame_axiomB_of_isSymm R φ⟩

/-- Crisp Sahlqvist correspondence: $(S, R) \Vdash \Box p \to \Diamond p$ if and only if $R$ is
serial. -/
theorem validOnFrame_box_imp_dia_var_iff_isSerial {R : SetRel S S} (p : K) :
    ((ModalFormula.var p).box.imp (ModalFormula.var p).dia).ValidOnFrame R ↔ R.IsSerial :=
  (SetRel.isSerial_iff_validOnFrame_axiomD_var p).symm

/-- Schematic Sahlqvist correspondence: $(S, R)$ validates $\Box \varphi \to \Diamond \varphi$ for
every formula $\varphi$ if and only if $R$ is serial. -/
theorem forall_validOnFrame_box_imp_dia_iff_isSerial (K : Type*) {R : SetRel S S} :
    (∀ φ : ModalFormula K, (φ.box.imp φ.dia).ValidOnFrame R) ↔ R.IsSerial :=
  (SetRel.isSerial_iff_forall_validOnFrame_axiomD K).symm

/-- Crisp Sahlqvist correspondence: $(S, R) \Vdash \Box p \to p$ if and only if $R$ is
reflexive. -/
theorem validOnFrame_box_imp_var_iff_isRefl {R : SetRel S S} (p : K) :
    ((ModalFormula.var p).box.imp (ModalFormula.var p)).ValidOnFrame R ↔ R.IsRefl :=
  (SetRel.isRefl_iff_validOnFrame_axiomT_var p).symm

/-- Schematic Sahlqvist correspondence: over a nonempty variable set $K$, $(S, R)$ validates
$\Box \varphi \to \varphi$ for every formula $\varphi$ if and only if $R$ is reflexive. -/
theorem forall_validOnFrame_box_imp_iff_isRefl (K : Type*) [Nonempty K] {R : SetRel S S} :
    (∀ φ : ModalFormula K, (φ.box.imp φ).ValidOnFrame R) ↔ R.IsRefl :=
  let ⟨p⟩ := ‹Nonempty K›; (SetRel.isRefl_iff_forall_validOnFrame_axiomT p).symm

/-- Crisp Sahlqvist correspondence: $(S, R) \Vdash p \to \Box\Diamond p$ if and only if $R$ is
symmetric. -/
theorem validOnFrame_var_imp_box_dia_iff_isSymm {R : SetRel S S} (p : K) :
    ((ModalFormula.var p).imp (ModalFormula.var p).dia.box).ValidOnFrame R ↔ R.IsSymm :=
  (SetRel.isSymm_iff_validOnFrame_axiomB_var p).symm

/-- Schematic Sahlqvist correspondence: over a nonempty variable set $K$, $(S, R)$ validates
$\varphi \to \Box\Diamond \varphi$ for every formula $\varphi$ if and only if $R$ is symmetric. -/
theorem forall_validOnFrame_imp_box_dia_iff_isSymm (K : Type*) [Nonempty K] {R : SetRel S S} :
    (∀ φ : ModalFormula K, (φ.imp φ.dia.box).ValidOnFrame R) ↔ R.IsSymm :=
  let ⟨p⟩ := ‹Nonempty K›; (SetRel.isSymm_iff_forall_validOnFrame_axiomB p).symm

/-- Crisp Sahlqvist correspondence: $(S, R) \Vdash \Box p \to \Box\Box p$ if and only if $R$ is
transitive. -/
theorem validOnFrame_box_imp_box_box_var_iff_isTrans {R : SetRel S S} (p : K) :
    ((ModalFormula.var p).box.imp (ModalFormula.var p).box.box).ValidOnFrame R ↔ R.IsTrans :=
  (SetRel.isTrans_iff_validOnFrame_axiomFour_var p).symm

/-- Schematic Sahlqvist correspondence: over a nonempty variable set $K$, $(S, R)$ validates
$\Box \varphi \to \Box\Box \varphi$ for every formula $\varphi$ if and only if $R$ is
transitive. -/
theorem forall_validOnFrame_box_imp_box_box_iff_isTrans (K : Type*) [Nonempty K]
    {R : SetRel S S} :
    (∀ φ : ModalFormula K, (φ.box.imp φ.box.box).ValidOnFrame R) ↔ R.IsTrans :=
  let ⟨p⟩ := ‹Nonempty K›; (SetRel.isTrans_iff_forall_validOnFrame_axiomFour p).symm

/-- Crisp Sahlqvist correspondence: $(S, R) \Vdash \Diamond p \to \Box\Diamond p$ if and only if
$R$ is Euclidean. -/
theorem validOnFrame_dia_imp_box_dia_var_iff_isEuclidean {R : SetRel S S} (p : K) :
    ((ModalFormula.var p).dia.imp (ModalFormula.var p).dia.box).ValidOnFrame R ↔ R.IsEuclidean :=
  (SetRel.isEuclidean_iff_validOnFrame_axiomFive_var p).symm

/-- Schematic Sahlqvist correspondence: over a nonempty variable set $K$, $(S, R)$ validates
$\Diamond \varphi \to \Box\Diamond \varphi$ for every formula $\varphi$ if and only if $R$ is
Euclidean. -/
theorem forall_validOnFrame_dia_imp_box_dia_iff_isEuclidean (K : Type*) [Nonempty K]
    {R : SetRel S S} :
    (∀ φ : ModalFormula K, (φ.dia.imp φ.dia.box).ValidOnFrame R) ↔ R.IsEuclidean :=
  let ⟨p⟩ := ‹Nonempty K›; (SetRel.isEuclidean_iff_forall_validOnFrame_axiomFive p).symm

end CrispApproximationModalLogic

end Papers.arxiv_2403_14026
