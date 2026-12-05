module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2412_10963.SimplicialLines
public import Papers.arxiv_2412_10963.SuspensionScenarios
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Complete Collections of Deterministic Distributions and Suspension Vertices

Formalizes Definition 5.5, Example 5.6,
Lemma 5.7, and Proposition 5.8 from
Section 5.2 of `arXiv:2412.10963v1`:

1. **Complete collections (`def:ComplColle`)**: defines `IsCompleteDetCollectionWith` and
   `IsCompleteDetCollection` for families $\{\varphi^{i,j}\}_{i,j \in \mathbb{Z}_m}$ of simplicial
   maps $L^{(3)} \to \Delta_{\mathbb{Z}_m}$, proves edge bijectivity
   (`IsCompleteDetCollectionWith.edge_bijective`), and verifies the odd-$m$ family
   `compDetCollectionExam` (`ex:compexam`).
2. **Intersection-uniqueness lemma (`lem:psih`)**: defines $\psi^h \colon L^{(3)} \to
   \Delta_{\mathbb{Z}_m}$ (`psiH`) and proves that if $\sum \lambda_{ij} \delta^{\varphi^{i,j}} =
   \sum \mu_{ij} (\psi^h \cdot \delta^{\varphi^{i,j}})$ for a complete collection, then
   $\lambda_{ij} = \mu_{ij} = 1/m^2$ (`eq_uniform_of_iConvexComb_detDist_eq_sMapAct`).
3. **Contextual suspension vertices (`pro:ConVertResult1`)**: constructs `suspDetVertex` from
   row averages `detAvgRow` and proves it is a vertex (`isVertex_suspDetVertex`) and contextual for
   $m \ge 2$ (`isContextual_suspDetVertex`).

## Main declarations

- `Papers.arxiv_2412_10963.IsCompleteDetCollectionWith`,
  `Papers.arxiv_2412_10963.IsCompleteDetCollection`,
  `Papers.arxiv_2412_10963.IsCompleteDetCollectionWith.edge_bijective`: complete collections of
  deterministic maps on $L^{(3)}$ (`def:ComplColle`).
- `Papers.arxiv_2412_10963.compDetCollectionExam`,
  `Papers.arxiv_2412_10963.isCompleteDetCollection_compDetCollectionExam`: arithmetic progression
  complete collection for odd $m$ (`ex:compexam`).
- `Papers.arxiv_2412_10963.psiH`,
  `Papers.arxiv_2412_10963.eq_uniform_of_iConvexComb_detDist_eq_sMapAct`,
  `Papers.arxiv_2412_10963.eq_uniformStdSimplex_of_iConvexComb_detDist_eq_sMapAct`: uniqueness of
  coefficients in the shifted convex intersection (`lem:psih`).
- `Papers.arxiv_2412_10963.detAvgRow`, `Papers.arxiv_2412_10963.iConvexComb_detAvgRow`,
  `Papers.arxiv_2412_10963.suspDetVertex`, `Papers.arxiv_2412_10963.isVertex_suspDetVertex`,
  `Papers.arxiv_2412_10963.isContextual_suspDetVertex`: contextual vertices on $\Sigma X$ from
  complete collections (`pro:ConVertResult1`).

## Source correspondence

- Section 5.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite Convexity

/-! ### 1. Complete Collections of Deterministic Distributions -/

/-- A family $\{\varphi^{i,j}\}_{i,j \in \mathbb{Z}_m}$ of simplicial maps
$L^{(3)} \to \Delta_{\mathbb{Z}_m}$ is a complete collection of deterministic distributions with
witness matrices $A, B \in \mathbb{Z}_m^{2 \times 2}$ and shift parameter $h \in \mathbb{Z}_m$. -/
def IsCompleteDetCollectionWith (m : ℕ) (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m) : Prop :=
  (∀ y : (deltaZMod m) _⦋1⦌, ∃ i j : ZMod m, (φ i j).app (op ⦋1⦌) (lineEdge 3 0) = y) ∧
    (∀ i j : ZMod m,
      (φ i j).app (op ⦋1⦌) (lineEdge 3 1) =
        deltaZMod1 (A 0 0 * i + A 0 1 * j) (A 1 0 * i + A 1 1 * j) ∧
      (φ i j).app (op ⦋1⦌) (lineEdge 3 2) =
        deltaZMod1 (B 0 0 * i + B 0 1 * j) (B 1 0 * i + B 1 1 * j)) ∧
    Nat.Coprime (A 0 0 * A 1 1 - A 0 1 * A 1 0).val m ∧
    Nat.Coprime (B 0 0 * B 1 1 - B 0 1 * B 1 0).val m ∧
    Nat.Coprime (A 0 1 * (B 1 0 - B 0 0 * h) - A 0 0 * (B 1 1 - B 0 1 * h)).val m

theorem isCompleteDetCollectionWith_def (m : ℕ)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m) :
    IsCompleteDetCollectionWith m φ A B h =
      ((∀ y : (deltaZMod m) _⦋1⦌, ∃ i j : ZMod m, (φ i j).app (op ⦋1⦌) (lineEdge 3 0) = y) ∧
        (∀ i j : ZMod m,
          (φ i j).app (op ⦋1⦌) (lineEdge 3 1) =
            deltaZMod1 (A 0 0 * i + A 0 1 * j) (A 1 0 * i + A 1 1 * j) ∧
          (φ i j).app (op ⦋1⦌) (lineEdge 3 2) =
            deltaZMod1 (B 0 0 * i + B 0 1 * j) (B 1 0 * i + B 1 1 * j)) ∧
        Nat.Coprime (A 0 0 * A 1 1 - A 0 1 * A 1 0).val m ∧
        Nat.Coprime (B 0 0 * B 1 1 - B 0 1 * B 1 0).val m ∧
        Nat.Coprime (A 0 1 * (B 1 0 - B 0 0 * h) - A 0 0 * (B 1 1 - B 0 1 * h)).val m) := by
  rfl

theorem isCompleteDetCollectionWith_iff (m : ℕ)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m) :
    IsCompleteDetCollectionWith m φ A B h ↔
      (∀ y : (deltaZMod m) _⦋1⦌, ∃ i j : ZMod m, (φ i j).app (op ⦋1⦌) (lineEdge 3 0) = y) ∧
        (∀ i j : ZMod m,
          (φ i j).app (op ⦋1⦌) (lineEdge 3 1) =
            deltaZMod1 (A 0 0 * i + A 0 1 * j) (A 1 0 * i + A 1 1 * j) ∧
          (φ i j).app (op ⦋1⦌) (lineEdge 3 2) =
            deltaZMod1 (B 0 0 * i + B 0 1 * j) (B 1 0 * i + B 1 1 * j)) ∧
        Nat.Coprime (A 0 0 * A 1 1 - A 0 1 * A 1 0).val m ∧
        Nat.Coprime (B 0 0 * B 1 1 - B 0 1 * B 1 0).val m ∧
        Nat.Coprime (A 0 1 * (B 1 0 - B 0 0 * h) - A 0 0 * (B 1 1 - B 0 1 * h)).val m := by
  rfl

/-- A family $\{\varphi^{i,j}\}_{i,j \in \mathbb{Z}_m}$ of simplicial maps
$L^{(3)} \to \Delta_{\mathbb{Z}_m}$ is a complete collection of deterministic distributions if
there exist $A, B \in \mathbb{Z}_m^{2 \times 2}$ and $h \in \mathbb{Z}_m$ witnessing
`IsCompleteDetCollectionWith m φ A B h`. -/
def IsCompleteDetCollection (m : ℕ) (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m)) :
    Prop :=
  ∃ (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m),
    IsCompleteDetCollectionWith m φ A B h

theorem isCompleteDetCollection_def (m : ℕ)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m)) :
    IsCompleteDetCollection m φ =
      ∃ (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m),
        IsCompleteDetCollectionWith m φ A B h := by
  rfl

theorem isCompleteDetCollection_iff (m : ℕ)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m)) :
    IsCompleteDetCollection m φ ↔
      ∃ (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m),
        IsCompleteDetCollectionWith m φ A B h := by
  rfl

private lemma zmod_isUnit_of_coprime {m : ℕ} [NeZero m] {x : ZMod m}
    (hx : Nat.Coprime x.val m) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime x.val m).2 hx

private lemma zmod_coprime_of_isUnit {m : ℕ} [NeZero m] {x : ZMod m} (hx : IsUnit x) :
    Nat.Coprime x.val m := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  exact hx

private lemma linear_two_injective {m : ℕ} [NeZero m] (M : Matrix (Fin 2) (Fin 2) (ZMod m))
    (hdet : Nat.Coprime (M 0 0 * M 1 1 - M 0 1 * M 1 0).val m) :
    Function.Injective (fun p : ZMod m × ZMod m ↦
      deltaZMod1 (M 0 0 * p.1 + M 0 1 * p.2) (M 1 0 * p.1 + M 1 1 * p.2)) := by
  set d : ZMod m := M 0 0 * M 1 1 - M 0 1 * M 1 0
  have hd : IsUnit d := zmod_isUnit_of_coprime hdet
  have hinv : Ring.inverse d * d = 1 := Ring.inverse_mul_cancel d hd
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have h0 : M 0 0 * i₁ + M 0 1 * j₁ = M 0 0 * i₂ + M 0 1 * j₂ := congrFun heq 0
  have h1 : M 1 0 * i₁ + M 1 1 * j₁ = M 1 0 * i₂ + M 1 1 * j₂ := congrFun heq 1
  have hi : i₁ = i₂ := by
    have hmul : d * i₁ = d * i₂ := by
      calc d * i₁ = M 1 1 * (M 0 0 * i₁ + M 0 1 * j₁) - M 0 1 * (M 1 0 * i₁ + M 1 1 * j₁) := by
            dsimp [d]; ring
        _ = M 1 1 * (M 0 0 * i₂ + M 0 1 * j₂) - M 0 1 * (M 1 0 * i₂ + M 1 1 * j₂) := by
            rw [h0, h1]
        _ = d * i₂ := by dsimp [d]; ring
    calc i₁ = (Ring.inverse d * d) * i₁ := by rw [hinv, one_mul]
      _ = Ring.inverse d * (d * i₁) := mul_assoc _ _ _
      _ = Ring.inverse d * (d * i₂) := by rw [hmul]
      _ = (Ring.inverse d * d) * i₂ := (mul_assoc _ _ _).symm
      _ = i₂ := by rw [hinv, one_mul]
  have hj : j₁ = j₂ := by
    have hmul : d * j₁ = d * j₂ := by
      calc d * j₁ = -M 1 0 * (M 0 0 * i₁ + M 0 1 * j₁) + M 0 0 * (M 1 0 * i₁ + M 1 1 * j₁) := by
            dsimp [d]; ring
        _ = -M 1 0 * (M 0 0 * i₂ + M 0 1 * j₂) + M 0 0 * (M 1 0 * i₂ + M 1 1 * j₂) := by
            rw [h0, h1]
        _ = d * j₂ := by dsimp [d]; ring
    calc j₁ = (Ring.inverse d * d) * j₁ := by rw [hinv, one_mul]
      _ = Ring.inverse d * (d * j₁) := mul_assoc _ _ _
      _ = Ring.inverse d * (d * j₂) := by rw [hmul]
      _ = (Ring.inverse d * d) * j₂ := (mul_assoc _ _ _).symm
      _ = j₂ := by rw [hinv, one_mul]
  exact Prod.ext hi hj

/-- For any complete collection on $L^{(3)}$, evaluating $(i, j) \mapsto \varphi^{i,j}_{\sigma_r}$
gives a bijection $\mathbb{Z}_m^2 \simeq (\Delta_{\mathbb{Z}_m})_1$ on each edge
$r \in \{0, 1, 2\}$. -/
theorem IsCompleteDetCollectionWith.edge_bijective {m : ℕ} [NeZero m]
    {φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m)}
    {A B : Matrix (Fin 2) (Fin 2) (ZMod m)} {h : ZMod m}
    (hφ : IsCompleteDetCollectionWith m φ A B h) (r : Fin 3) :
    Function.Bijective (fun p : ZMod m × ZMod m ↦ (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 r)) := by
  have hcard : Fintype.card (ZMod m × ZMod m) = Fintype.card ((deltaZMod m) _⦋1⦌) := by
    change Fintype.card (ZMod m × ZMod m) = Fintype.card (Fin 2 → ZMod m)
    simp [Fintype.card_prod, ZMod.card, sq]
  fin_cases r
  · rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun y ↦ ?_, hcard⟩
    rcases hφ.1 y with ⟨i, j, hij⟩
    exact ⟨(i, j), hij⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, hcard⟩
    change Function.Injective (fun p : ZMod m × ZMod m ↦ (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 1))
    have heq : (fun p : ZMod m × ZMod m ↦ (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 1)) =
        fun p ↦ deltaZMod1 (A 0 0 * p.1 + A 0 1 * p.2) (A 1 0 * p.1 + A 1 1 * p.2) :=
      funext fun p ↦ (hφ.2.1 p.1 p.2).1
    rw [heq]
    exact linear_two_injective A hφ.2.2.1
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, hcard⟩
    change Function.Injective (fun p : ZMod m × ZMod m ↦ (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 2))
    have heq : (fun p : ZMod m × ZMod m ↦ (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 2)) =
        fun p ↦ deltaZMod1 (B 0 0 * p.1 + B 0 1 * p.2) (B 1 0 * p.1 + B 1 1 * p.2) :=
      funext fun p ↦ (hφ.2.1 p.1 p.2).2
    rw [heq]
    exact linear_two_injective B hφ.2.2.2.1

/-! ### 2. Arithmetic Progression Complete Collection -/

/-- Canonical complete collection of deterministic distributions for odd $m$, assigning $(i, i +
j, i + 2j, i + 3j)$ to the four vertices of $L^{(3)}$.
-/
def compDetCollectionExam (m : ℕ) (i j : ZMod m) : lineSSet 3 ⟶ deltaZMod m :=
  (lineDeltaHomEquiv 3 m).symm ![i, i + j, i + 2 * j, i + 3 * j]

theorem compDetCollectionExam_def (m : ℕ) (i j : ZMod m) :
    compDetCollectionExam m i j =
      (lineDeltaHomEquiv 3 m).symm ![i, i + j, i + 2 * j, i + 3 * j] := by
  rfl

@[simp, grind =]
theorem lineDeltaHomEquiv_compDetCollectionExam (m : ℕ) (i j : ZMod m) :
    lineDeltaHomEquiv 3 m (compDetCollectionExam m i j) = ![i, i + j, i + 2 * j, i + 3 * j] :=
  (lineDeltaHomEquiv 3 m).apply_symm_apply _

@[simp, grind =]
theorem compDetCollectionExam_edge_zero (m : ℕ) (i j : ZMod m) :
    (compDetCollectionExam m i j).app (op ⦋1⦌) (lineEdge 3 0) = deltaZMod1 i (i + j) := by
  rw [compDetCollectionExam_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem compDetCollectionExam_edge_one (m : ℕ) (i j : ZMod m) :
    (compDetCollectionExam m i j).app (op ⦋1⦌) (lineEdge 3 1) =
      deltaZMod1 (i + j) (i + 2 * j) := by
  rw [compDetCollectionExam_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem compDetCollectionExam_edge_two (m : ℕ) (i j : ZMod m) :
    (compDetCollectionExam m i j).app (op ⦋1⦌) (lineEdge 3 2) =
      deltaZMod1 (i + 2 * j) (i + 3 * j) := by
  rw [compDetCollectionExam_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

/-- Verification that `compDetCollectionExam m` is a complete collection for every odd $m$
(`ex:compexam`). -/
theorem isCompleteDetCollection_compDetCollectionExam {m : ℕ} (hm : Odd m) :
    IsCompleteDetCollectionWith m (compDetCollectionExam m)
      !![1, 1; 1, 2] !![1, 2; 1, 3] 0 := by
  have hm_ne : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hm_nz : NeZero m := ⟨hm_ne⟩
  have hA00 : (!![(1 : ZMod m), 1; 1, 2]) 0 0 = 1 := rfl
  have hA01 : (!![(1 : ZMod m), 1; 1, 2]) 0 1 = 1 := rfl
  have hA10 : (!![(1 : ZMod m), 1; 1, 2]) 1 0 = 1 := rfl
  have hA11 : (!![(1 : ZMod m), 1; 1, 2]) 1 1 = 2 := rfl
  have hB00 : (!![(1 : ZMod m), 2; 1, 3]) 0 0 = 1 := rfl
  have hB01 : (!![(1 : ZMod m), 2; 1, 3]) 0 1 = 2 := rfl
  have hB10 : (!![(1 : ZMod m), 2; 1, 3]) 1 0 = 1 := rfl
  have hB11 : (!![(1 : ZMod m), 2; 1, 3]) 1 1 = 3 := rfl
  rw [isCompleteDetCollectionWith_iff]
  refine ⟨fun y ↦ ⟨y 0, y 1 - y 0, ?_⟩, fun i j ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [compDetCollectionExam_edge_zero]
    funext k
    fin_cases k
    · rfl
    · change y 0 + (y 1 - y 0) = y 1
      ring
  · rw [compDetCollectionExam_edge_one, hA00, hA01, hA10, hA11]
    congr 1 <;> ring
  · rw [compDetCollectionExam_edge_two, hB00, hB01, hB10, hB11]
    congr 1 <;> ring
  · rw [hA00, hA01, hA10, hA11]
    have h1 : (1 : ZMod m) * 2 - 1 * 1 = 1 := by ring
    rw [h1]
    exact @zmod_coprime_of_isUnit m hm_nz 1 isUnit_one
  · rw [hB00, hB01, hB10, hB11]
    have h1 : (1 : ZMod m) * 3 - 2 * 1 = 1 := by ring
    rw [h1]
    exact @zmod_coprime_of_isUnit m hm_nz 1 isUnit_one
  · rw [hA00, hA01, hB00, hB01, hB10, hB11]
    have h2 : (1 : ZMod m) * (1 - 1 * 0) - 1 * (3 - 2 * 0) = -2 := by ring
    rw [h2]
    have hcop2 : Nat.Coprime 2 m := by
      rcases hm with ⟨k, rfl⟩
      rw [Nat.Coprime, Nat.gcd_rec]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [hmod]
      rfl
    have hu2 : IsUnit (2 : ZMod m) := by
      simpa using (ZMod.isUnit_iff_coprime 2 m).2 hcop2
    exact @zmod_coprime_of_isUnit m hm_nz (-2) hu2.neg

/-! ### 3. The Shift Map $\psi^h$ and Intersection Uniqueness -/

/-- The simplicial map $\psi^h \colon L^{(3)} \to \Delta_{\mathbb{Z}_m}$
with edge values $\psi^h_{\sigma_1} = (0, 0)$, $\psi^h_{\sigma_2} = (0, 1)$, and
$\psi^h_{\sigma_3} = (1, h)$. -/
def psiH (m : ℕ) (h : ZMod m) : lineSSet 3 ⟶ deltaZMod m :=
  (lineDeltaHomEquiv 3 m).symm ![0, 0, 1, h]

theorem psiH_def (m : ℕ) (h : ZMod m) :
    psiH m h = (lineDeltaHomEquiv 3 m).symm ![0, 0, 1, h] := by
  rfl

@[simp, grind =]
theorem psiH_edge_zero (m : ℕ) (h : ZMod m) :
    (psiH m h).app (op ⦋1⦌) (lineEdge 3 0) = deltaZMod1 0 0 := by
  rw [psiH_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem psiH_edge_one (m : ℕ) (h : ZMod m) :
    (psiH m h).app (op ⦋1⦌) (lineEdge 3 1) = deltaZMod1 0 1 := by
  rw [psiH_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem psiH_edge_two (m : ℕ) (h : ZMod m) :
    (psiH m h).app (op ⦋1⦌) (lineEdge 3 2) = deltaZMod1 1 h := by
  rw [psiH_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

private lemma deltaZMod1_add (m : ℕ) (a₁ b₁ a₂ b₂ : ZMod m) :
    deltaZMod1 a₁ b₁ + deltaZMod1 a₂ b₂ = deltaZMod1 (a₁ + a₂) (b₁ + b₂) := by
  funext k
  fin_cases k <;> rfl

private lemma deltaZMod1_zero_zero (m : ℕ) :
    deltaZMod1 (0 : ZMod m) 0 = (0 : (deltaZMod m) _⦋1⦌) := by
  funext k
  fin_cases k <;> rfl

/-- Uniqueness of uniform weights for a complete collection $\{\varphi^{i,j}\}$ on $L^{(3)}$:
any equality $\sum \lambda_{ij} \delta^{\varphi^{i,j}} =
\sum \mu_{ij} (\psi^h \cdot \delta^{\varphi^{i,j}})$ forces $\lambda_{ij} = \mu_{ij} = 1/m^2$
for all $i, j \in \mathbb{Z}_m$. -/
theorem eq_uniform_of_iConvexComb_detDist_eq_sMapAct (m : ℕ) [NeZero m]
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m)
    (hφ : IsCompleteDetCollectionWith m φ A B h)
    (lam mu : StdSimplex ℝ (ZMod m × ZMod m))
    (heq : iConvexComb lam (fun p ↦ detDist (φ p.1 p.2)) =
      iConvexComb mu (fun p ↦ sMapAct (psiH m h) (detDist (φ p.1 p.2)))) :
    ∀ i j : ZMod m, lam.weights (i, j) = ((m : ℝ) ^ 2)⁻¹ ∧ mu.weights (i, j) = ((m : ℝ) ^ 2)⁻¹ := by
  have hmatch : ∀ (r : Fin 3) (p₁ p₂ : ZMod m × ZMod m),
      (psiH m h).app (op ⦋1⦌) (lineEdge 3 r) + (φ p₂.1 p₂.2).app (op ⦋1⦌) (lineEdge 3 r) =
        (φ p₁.1 p₁.2).app (op ⦋1⦌) (lineEdge 3 r) →
      lam.weights p₁ = mu.weights p₂ := by
    intro r p₁ p₂ hshift
    have hinj : Function.Injective
        (fun p : ZMod m × ZMod m ↦ (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 r)) :=
      (hφ.edge_bijective r).injective
    have hprob := congrArg (fun d : sDist (lineSSet 3) (deltaZMod m) ↦
      d.prob (lineEdge 3 r) ((φ p₁.1 p₁.2).app (op ⦋1⦌) (lineEdge 3 r))) heq
    rw [sDist.prob_iConvexComb, sDist.prob_iConvexComb,
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hprob
    have hlhs : ∑ p : ZMod m × ZMod m,
        lam.weights p * (detDist (φ p.1 p.2)).prob (lineEdge 3 r)
          ((φ p₁.1 p₁.2).app (op ⦋1⦌) (lineEdge 3 r)) = lam.weights p₁ := by
      rw [Finset.sum_eq_single p₁]
      · rw [detDist_prob, ite_eq_left_iff.2 (fun hne ↦ absurd rfl hne), mul_one]
      · intro p _ hp
        rw [detDist_prob, ite_eq_right_iff.2 (fun heqp ↦ False.elim (hp (hinj heqp))), mul_zero]
      · intro hnu; exact absurd (Finset.mem_univ p₁) hnu
    have hrhs : ∑ p : ZMod m × ZMod m,
        mu.weights p * (sMapAct (psiH m h) (detDist (φ p.1 p.2))).prob (lineEdge 3 r)
          ((φ p₁.1 p₁.2).app (op ⦋1⦌) (lineEdge 3 r)) = mu.weights p₂ := by
      rw [Finset.sum_eq_single p₂]
      · rw [sMapAct_detDist, detDist_prob, sMapAdd_app,
          ite_eq_left_iff.2 (fun hne ↦ absurd hshift hne), mul_one]
      · intro p _ hp
        rw [sMapAct_detDist, detDist_prob, sMapAdd_app]
        have hne : (psiH m h).app (op ⦋1⦌) (lineEdge 3 r) +
            (φ p.1 p.2).app (op ⦋1⦌) (lineEdge 3 r) ≠
            (φ p₁.1 p₁.2).app (op ⦋1⦌) (lineEdge 3 r) := by
          intro hsum
          apply hp
          apply hinj
          exact add_left_cancel (hsum.trans hshift.symm)
        rw [ite_eq_right_iff.2 (fun hsum ↦ False.elim (hne hsum)), mul_zero]
      · intro hnu; exact absurd (Finset.mem_univ p₂) hnu
    rw [hlhs, hrhs] at hprob
    exact hprob
  have hlam_mu : ∀ i j : ZMod m, lam.weights (i, j) = mu.weights (i, j) := fun i j ↦
    hmatch 0 (i, j) (i, j) (by rw [psiH_edge_zero, deltaZMod1_zero_zero, zero_add])
  set detA : ZMod m := A 0 0 * A 1 1 - A 0 1 * A 1 0
  have hdetA : IsUnit detA := zmod_isUnit_of_coprime hφ.2.2.1
  have hinvA : Ring.inverse detA * detA = 1 := Ring.inverse_mul_cancel detA hdetA
  let a : ZMod m := Ring.inverse detA * A 0 1
  let b : ZMod m := Ring.inverse detA * (-A 0 0)
  have hshift_ab : ∀ i j : ZMod m, lam.weights (i, j) = lam.weights (i + a, j + b) := fun i j ↦ by
    refine (hmatch 1 (i, j) (i + a, j + b) ?_).trans (hlam_mu _ _).symm
    rw [psiH_edge_one, (hφ.2.1 (i + a) (j + b)).1, (hφ.2.1 i j).1, deltaZMod1_add]
    congr 1
    · calc (0 : ZMod m) + (A 0 0 * (i + a) + A 0 1 * (j + b))
          = A 0 0 * i + A 0 1 * j + Ring.inverse detA * (A 0 0 * A 0 1 - A 0 1 * A 0 0) := by
              dsimp [a, b]; ring
        _ = A 0 0 * i + A 0 1 * j := by ring
    · calc (1 : ZMod m) + (A 1 0 * (i + a) + A 1 1 * (j + b))
          = A 1 0 * i + A 1 1 * j + 1 - Ring.inverse detA * detA := by
              dsimp [a, b, detA]; ring
        _ = A 1 0 * i + A 1 1 * j := by rw [hinvA]; ring
  set detB : ZMod m := B 0 0 * B 1 1 - B 0 1 * B 1 0
  have hdetB : IsUnit detB := zmod_isUnit_of_coprime hφ.2.2.2.1
  have hinvB : Ring.inverse detB * detB = 1 := Ring.inverse_mul_cancel detB hdetB
  let c : ZMod m := Ring.inverse detB * (h * B 0 1 - B 1 1)
  let d : ZMod m := Ring.inverse detB * (B 1 0 - B 0 0 * h)
  have hshift_cd : ∀ i j : ZMod m, lam.weights (i, j) = lam.weights (i + c, j + d) := fun i j ↦ by
    refine (hmatch 2 (i, j) (i + c, j + d) ?_).trans (hlam_mu _ _).symm
    rw [psiH_edge_two, (hφ.2.1 (i + c) (j + d)).2, (hφ.2.1 i j).2, deltaZMod1_add]
    congr 1
    · calc (1 : ZMod m) + (B 0 0 * (i + c) + B 0 1 * (j + d))
          = B 0 0 * i + B 0 1 * j + 1 - Ring.inverse detB * detB := by
              dsimp [c, d, detB]; ring
        _ = B 0 0 * i + B 0 1 * j := by rw [hinvB]; ring
    · calc h + (B 1 0 * (i + c) + B 1 1 * (j + d))
          = B 1 0 * i + B 1 1 * j + h - h * (Ring.inverse detB * detB) := by
              dsimp [c, d, detB]; ring
        _ = B 1 0 * i + B 1 1 * j := by rw [hinvB]; ring
  set detCD : ZMod m := a * d - b * c
  have hdetCD_eq :
      detCD = Ring.inverse detA * Ring.inverse detB *
        (A 0 1 * (B 1 0 - B 0 0 * h) - A 0 0 * (B 1 1 - B 0 1 * h)) := by
    dsimp [detCD, a, b, c, d]
    ring
  have hdetCD : IsUnit detCD := by
    rw [hdetCD_eq]
    have hinvA_u : IsUnit (Ring.inverse detA) := by
      rw [Ring.inverse_of_isUnit hdetA]
      exact Units.isUnit _
    have hinvB_u : IsUnit (Ring.inverse detB) := by
      rw [Ring.inverse_of_isUnit hdetB]
      exact Units.isUnit _
    exact (hinvA_u.mul hinvB_u).mul (zmod_isUnit_of_coprime hφ.2.2.2.2)
  have hinvCD : Ring.inverse detCD * detCD = 1 := Ring.inverse_mul_cancel detCD hdetCD
  have hstep_ab : ∀ (k : ℕ) (i j : ZMod m),
      lam.weights (i, j) = lam.weights (i + (k : ZMod m) * a, j + (k : ZMod m) * b) := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      rw [ih i j, hshift_ab]
      congr 2 <;> push_cast <;> ring
  have hstep_cd : ∀ (s : ℕ) (i j : ZMod m),
      lam.weights (i, j) = lam.weights (i + (s : ZMod m) * c, j + (s : ZMod m) * d) := by
    intro s
    induction s with
    | zero => intro i j; simp
    | succ s ih =>
      intro i j
      rw [ih i j, hshift_cd]
      congr 2 <;> push_cast <;> ring
  have hconst : ∀ i j : ZMod m, lam.weights (i, j) = lam.weights (0, 0) := fun i j ↦ by
    let k : ℕ := (Ring.inverse detCD * (d * i - c * j)).val
    let s : ℕ := (Ring.inverse detCD * (-b * i + a * j)).val
    have hk : (k : ZMod m) = Ring.inverse detCD * (d * i - c * j) := ZMod.natCast_zmod_val _
    have hs : (s : ZMod m) = Ring.inverse detCD * (-b * i + a * j) := ZMod.natCast_zmod_val _
    have hi : (0 : ZMod m) + (k : ZMod m) * a + (s : ZMod m) * c = i := by
      calc (0 : ZMod m) + (k : ZMod m) * a + (s : ZMod m) * c
          = Ring.inverse detCD * detCD * i := by
              rw [hk, hs]
              dsimp [detCD]
              ring
        _ = i := by rw [hinvCD, one_mul]
    have hj : (0 : ZMod m) + (k : ZMod m) * b + (s : ZMod m) * d = j := by
      calc (0 : ZMod m) + (k : ZMod m) * b + (s : ZMod m) * d
          = Ring.inverse detCD * detCD * j := by
              rw [hk, hs]
              dsimp [detCD]
              ring
        _ = j := by rw [hinvCD, one_mul]
    have h00 := (hstep_ab k 0 0).trans (hstep_cd s ((0 : ZMod m) + (k : ZMod m) * a)
      ((0 : ZMod m) + (k : ZMod m) * b))
    rw [hi, hj] at h00
    exact h00.symm
  have hsum : (m : ℝ) ^ 2 * lam.weights (0, 0) = 1 := by
    have htot := lam.total_of_fintype
    have hcongr : ∑ p : ZMod m × ZMod m, lam.weights p =
        ∑ _ : ZMod m × ZMod m, lam.weights (0, 0) :=
      Finset.sum_congr rfl fun p _ ↦ hconst p.1 p.2
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, Nat.cast_mul, ← sq] at htot
    exact htot
  have hlam00 : lam.weights (0, 0) = ((m : ℝ) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right hsum
  intro i j
  have hl : lam.weights (i, j) = ((m : ℝ) ^ 2)⁻¹ := (hconst i j).trans hlam00
  exact ⟨hl, (hlam_mu i j).symm.trans hl⟩

/-- `StdSimplex`-equality form of uniform-weight uniqueness for a complete collection of
deterministic distributions on $L^{(3)}$. -/
theorem eq_uniformStdSimplex_of_iConvexComb_detDist_eq_sMapAct (m : ℕ) [NeZero m]
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m)
    (hφ : IsCompleteDetCollectionWith m φ A B h)
    (lam mu : StdSimplex ℝ (ZMod m × ZMod m))
    (heq : iConvexComb lam (fun p ↦ detDist (φ p.1 p.2)) =
      iConvexComb mu (fun p ↦ sMapAct (psiH m h) (detDist (φ p.1 p.2)))) :
    lam = uniformStdSimplex (ZMod m × ZMod m) ∧ mu = uniformStdSimplex (ZMod m × ZMod m) := by
  have hw := eq_uniform_of_iConvexComb_detDist_eq_sMapAct m φ A B h hφ lam mu heq
  constructor <;> apply StdSimplex.ext <;> ext ⟨i, j⟩ <;>
    simp only [uniformStdSimplex_weights_apply, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow]
  · exact (hw i j).1
  · exact (hw i j).2

/-! ### 4. Contextual Vertices on Suspensions -/

/-- Row average $p^j = \frac{1}{m} \sum_{i \in \mathbb{Z}_m} q^{i,j}$ over the first index
$i \in \mathbb{Z}_m$. -/
noncomputable def detAvgRow (m : ℕ) [NeZero m] {X : SSet.{0}}
    (q : ZMod m → ZMod m → sDist X (deltaZMod m)) (j : ZMod m) : sDist X (deltaZMod m) :=
  iConvexComb (uniformStdSimplex (ZMod m)) (fun i ↦ q i j)

theorem detAvgRow_def (m : ℕ) [NeZero m] {X : SSet.{0}}
    (q : ZMod m → ZMod m → sDist X (deltaZMod m)) (j : ZMod m) :
    detAvgRow m q j = iConvexComb (uniformStdSimplex (ZMod m)) (fun i ↦ q i j) := by
  rfl

private lemma sDist_iConvexComb_uniform_swap {X Y : SSet.{0}} {m : ℕ} [NeZero m]
    (f : ZMod m → ZMod m → sDist X Y) :
    iConvexComb (uniformStdSimplex (ZMod m))
        (fun j ↦ iConvexComb (uniformStdSimplex (ZMod m)) (fun i ↦ f i j)) =
      iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ f p.1 p.2) := by
  apply sDist.ext_prob
  intro n x y
  have hinner : ∀ j : ZMod m,
      (iConvexComb (uniformStdSimplex (ZMod m)) (fun i ↦ f i j)).prob x y =
        ∑ i : ZMod m, (m : ℝ)⁻¹ * (f i j).prob x y := fun j ↦ by
    rw [sDist.prob_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uniformStdSimplex_weights_apply, ZMod.card]
  rw [sDist.prob_iConvexComb, sDist.prob_iConvexComb,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  simp_rw [hinner, uniformStdSimplex_weights_apply, Fintype.card_prod, ZMod.card,
    Nat.cast_mul, mul_inv, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Averaging `detAvgRow m q` uniformly over $j \in \mathbb{Z}_m$ yields the uniform
$m^2$-average $\frac{1}{m^2} \sum_{i,j} q^{i,j}$. -/
theorem iConvexComb_detAvgRow (m : ℕ) [NeZero m] {X : SSet.{0}}
    (q : ZMod m → ZMod m → sDist X (deltaZMod m)) :
    iConvexComb (uniformStdSimplex (ZMod m)) (detAvgRow m q) =
      iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2) :=
  sDist_iConvexComb_uniform_swap q

/-- Suspension simplicial distribution constructed from a family $\{q^{i,j}\}$ and symmetry map
$\psi$ satisfying $\frac{1}{m^2}\sum_{i,j} q^{i,j} = \psi \cdot \frac{1}{m^2}\sum_{i,j} q^{i,j}$.
-/
noncomputable def suspDetVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    {m : ℕ} [NeZero m] (q : ZMod m → ZMod m → sDist X (deltaZMod m))
    (ψ : X ⟶ deltaZMod m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2) =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2))) :
    sDist (suspSSet X) (deltaZMod m) :=
  suspMkComb hXconn m (uniformStdSimplex (ZMod m)) (uniformStdSimplex (ZMod m))
    (detAvgRow m q) (fun j ↦ sMapAct ψ (detAvgRow m q j))
    (by
      rw [iConvexComb_detAvgRow, ← sMapAct_iConvexComb, iConvexComb_detAvgRow]
      exact hbal)

theorem suspDetVertex_def {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    {m : ℕ} [NeZero m] (q : ZMod m → ZMod m → sDist X (deltaZMod m))
    (ψ : X ⟶ deltaZMod m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2) =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2))) :
    suspDetVertex hXconn q ψ hbal =
      suspMkComb hXconn m (uniformStdSimplex (ZMod m)) (uniformStdSimplex (ZMod m))
        (detAvgRow m q) (fun j ↦ sMapAct ψ (detAvgRow m q j))
        (by
          rw [iConvexComb_detAvgRow, ← sMapAct_iConvexComb, iConvexComb_detAvgRow]
          exact hbal) := by
  rfl

private lemma mem_convHull_range_eq {A ι : Type*} [ConvexSpace ℝ A] (f : ι → A) {a : A}
    (ha : a ∈ convHull (Set.range f)) :
    ∃ w : StdSimplex ℝ ι, iConvexComb w f = a := by
  classical
  rw [mem_convHull_iff] at ha
  rcases ha with ⟨w, rfl⟩
  let g : ↥(Set.range f) → ι := fun s ↦ Classical.choose s.2
  refine ⟨w.map g, ?_⟩
  rw [iConvexComb_map]
  exact iConvexComb_congr fun s _ ↦ Classical.choose_spec s.2

/-- Vertex characterization for `suspDetVertex`: under closedness of each slice $\{q^{i,j}\}_{i}$,
restriction to a complete collection on $L^{(3)}$, and $\psi$-balance, `suspDetVertex` is a
vertex of $\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m})$. -/
theorem isVertex_suspDetVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (hXfg : IsFinitelyGeneratedSSet X) {m : ℕ} [NeZero m]
    (q : ZMod m → ZMod m → sDist X (deltaZMod m))
    (hq_closed : ∀ j : ZMod m, IsClosedVertexSet (fun i ↦ q i j))
    (ιL : lineSSet 3 ⟶ X)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m)
    (hιL : ∀ i j : ZMod m, pullbackMeas ιL (deltaZMod m) (q i j) = detDist (φ i j))
    (hcomp : IsCompleteDetCollectionWith m φ A B h)
    (ψ : X ⟶ deltaZMod m) (hψ_L : ιL ≫ ψ = psiH m h)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2) =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2))) :
    IsVertex (suspDetVertex hXconn q ψ hbal) := by
  let p := suspDetVertex hXconn q ψ hbal
  rw [isVertex_susp_iff_cone_unique hXfg m p]
  intro p' p'' hp' hp'' hbase
  have hm_ne : ((m : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))
  have hw_unif : ∀ j : ZMod m, (uniformStdSimplex (ZMod m)).weights j ≠ 0 := fun j ↦ by
    rw [uniformStdSimplex_weights_apply, ZMod.card]
    exact hm_ne
  have hvsupp_in :
      Vsupp (pullbackMeas (suspInl X) (deltaZMod m) p) =
        Set.range (fun r : ZMod m × ZMod m ↦ coneBeta X hXconn m r.2 (q r.1 r.2)) := by
    rw [vsupp_cone_eq hXconn m]
    have hcomp_val : ∀ j : ZMod m,
        ((coneSDistEquiv X hXconn m (pullbackMeas (suspInl X) (deltaZMod m) p)).comp j).val =
          some (detAvgRow m q j) := fun j ↦ by
      dsimp only [p]
      rw [← suspConeInlProj_apply, suspDetVertex_def, suspConeInlProj_suspMkComb_comp,
        PointedConvex.ofOption_val_of_ne_zero _ _ _ (hw_unif j)]
    ext v
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, hj, u, hu, rfl⟩
      have hu_get : ((coneSDistEquiv X hXconn m
          (pullbackMeas (suspInl X) (deltaZMod m) p)).comp j).val.get hj = detAvgRow m q j :=
        Option.some.inj (by rw [Option.some_get, hcomp_val j])
      rw [hu_get, detAvgRow_def,
        (isClosedVertexSet_iff_vsupp_uniform (fun i ↦ q i j)
            ((isClosedVertexSet_iff _).1 (hq_closed j)).1).1 (hq_closed j)] at hu
      rcases hu with ⟨i, rfl⟩
      exact ⟨i, j, rfl⟩
    · rintro ⟨i, j, rfl⟩
      have hj : ((coneSDistEquiv X hXconn m
          (pullbackMeas (suspInl X) (deltaZMod m) p)).comp j).val.isSome := by
        rw [hcomp_val j]; rfl
      refine ⟨j, hj, q i j, ?_, rfl⟩
      have hu_get : ((coneSDistEquiv X hXconn m
          (pullbackMeas (suspInl X) (deltaZMod m) p)).comp j).val.get hj = detAvgRow m q j :=
        Option.some.inj (by rw [Option.some_get, hcomp_val j])
      rw [hu_get, detAvgRow_def,
        (isClosedVertexSet_iff_vsupp_uniform (fun i' ↦ q i' j)
            ((isClosedVertexSet_iff _).1 (hq_closed j)).1).1 (hq_closed j)]
      exact ⟨i, rfl⟩
  have hvsupp_out :
      Vsupp (pullbackMeas (suspInr X) (deltaZMod m) p) =
        Set.range
          (fun r : ZMod m × ZMod m ↦ coneBeta X hXconn m r.2 (sMapAct ψ (q r.1 r.2))) := by
    rw [vsupp_cone_eq hXconn m]
    have hcomp_val : ∀ j : ZMod m,
        ((coneSDistEquiv X hXconn m (pullbackMeas (suspInr X) (deltaZMod m) p)).comp j).val =
          some (sMapAct ψ (detAvgRow m q j)) := fun j ↦ by
      dsimp only [p]
      rw [← suspConeInrProj_apply, suspDetVertex_def, suspConeInrProj_suspMkComb_comp,
        PointedConvex.ofOption_val_of_ne_zero _ _ _ (hw_unif j)]
    ext v
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, hj, u, hu, rfl⟩
      have hu_get : ((coneSDistEquiv X hXconn m
          (pullbackMeas (suspInr X) (deltaZMod m) p)).comp j).val.get hj =
            sMapAct ψ (detAvgRow m q j) :=
        Option.some.inj (by rw [Option.some_get, hcomp_val j])
      rw [hu_get, vsupp_sMapAct, detAvgRow_def,
        (isClosedVertexSet_iff_vsupp_uniform (fun i ↦ q i j)
            ((isClosedVertexSet_iff _).1 (hq_closed j)).1).1 (hq_closed j)] at hu
      rcases hu with ⟨u', ⟨i, rfl⟩, rfl⟩
      exact ⟨i, j, rfl⟩
    · rintro ⟨i, j, rfl⟩
      have hj : ((coneSDistEquiv X hXconn m
          (pullbackMeas (suspInr X) (deltaZMod m) p)).comp j).val.isSome := by
        rw [hcomp_val j]; rfl
      refine ⟨j, hj, sMapAct ψ (q i j), ?_, rfl⟩
      have hu_get : ((coneSDistEquiv X hXconn m
          (pullbackMeas (suspInr X) (deltaZMod m) p)).comp j).val.get hj =
            sMapAct ψ (detAvgRow m q j) :=
        Option.some.inj (by rw [Option.some_get, hcomp_val j])
      rw [hu_get, vsupp_sMapAct, detAvgRow_def,
        (isClosedVertexSet_iff_vsupp_uniform (fun i' ↦ q i' j)
            ((isClosedVertexSet_iff _).1 (hq_closed j)).1).1 (hq_closed j)]
      exact ⟨q i j, ⟨i, rfl⟩, rfl⟩
  rw [hvsupp_in] at hp'
  rw [hvsupp_out] at hp''
  obtain ⟨lam, hlam⟩ := mem_convHull_range_eq _ hp'
  obtain ⟨mu, hmu⟩ := mem_convHull_range_eq _ hp''
  have hbase_X :
      iConvexComb lam (fun r ↦ q r.1 r.2) = iConvexComb mu (fun r ↦ sMapAct ψ (q r.1 r.2)) := by
    have hl : pullbackMeas (coneIncl X) (deltaZMod m) p' = iConvexComb lam (fun r ↦ q r.1 r.2) := by
      rw [← hlam, (pullbackMeas (coneIncl X) (deltaZMod m)).isAffineMap.map_iConvexComb]
      dsimp only [Function.comp_def]
      exact iConvexComb_congr fun r _ ↦ pullbackMeas_coneIncl_coneBeta X hXconn m r.2 (q r.1 r.2)
    have hr : pullbackMeas (coneIncl X) (deltaZMod m) p'' =
        iConvexComb mu (fun r ↦ sMapAct ψ (q r.1 r.2)) := by
      rw [← hmu, (pullbackMeas (coneIncl X) (deltaZMod m)).isAffineMap.map_iConvexComb]
      dsimp only [Function.comp_def]
      exact iConvexComb_congr fun r _ ↦
        pullbackMeas_coneIncl_coneBeta X hXconn m r.2 (sMapAct ψ (q r.1 r.2))
    rw [← hl, ← hr, hbase]
  have hbase_L :
      iConvexComb lam (fun r ↦ detDist (φ r.1 r.2)) =
        iConvexComb mu (fun r ↦ sMapAct (psiH m h) (detDist (φ r.1 r.2))) := by
    have hL := congrArg (pullbackMeas ιL (deltaZMod m)) hbase_X
    rw [(pullbackMeas ιL (deltaZMod m)).isAffineMap.map_iConvexComb,
      (pullbackMeas ιL (deltaZMod m)).isAffineMap.map_iConvexComb] at hL
    dsimp only [Function.comp_def] at hL
    have hl_congr : iConvexComb lam (fun r ↦ pullbackMeas ιL (deltaZMod m) (q r.1 r.2)) =
        iConvexComb lam (fun r ↦ detDist (φ r.1 r.2)) :=
      iConvexComb_congr fun r _ ↦ hιL r.1 r.2
    have hr_congr :
        iConvexComb mu (fun r ↦ pullbackMeas ιL (deltaZMod m) (sMapAct ψ (q r.1 r.2))) =
          iConvexComb mu (fun r ↦ sMapAct (psiH m h) (detDist (φ r.1 r.2))) :=
      iConvexComb_congr fun r _ ↦ by
        rw [pullbackMeas_sMapAct, hψ_L, hιL]
    rw [hl_congr, hr_congr] at hL
    exact hL
  obtain ⟨hlam_eq, hmu_eq⟩ :=
    eq_uniformStdSimplex_of_iConvexComb_detDist_eq_sMapAct m φ A B h hcomp lam mu hbase_L
  constructor
  · dsimp only [p]
    rw [← hlam, hlam_eq, suspDetVertex_def, pullbackMeas_suspInl_suspMkComb]
    symm
    calc iConvexComb (uniformStdSimplex (ZMod m)) (fun j ↦ coneBeta X hXconn m j (detAvgRow m q j))
        = iConvexComb (uniformStdSimplex (ZMod m))
            (fun j ↦ iConvexComb (uniformStdSimplex (ZMod m))
              (fun i ↦ coneBeta X hXconn m j (q i j))) :=
          iConvexComb_congr fun j _ ↦ by
            rw [detAvgRow_def, (coneBeta X hXconn m j).isAffineMap.map_iConvexComb]
            dsimp only [Function.comp_def]
      _ = iConvexComb (uniformStdSimplex (ZMod m × ZMod m))
            (fun r ↦ coneBeta X hXconn m r.2 (q r.1 r.2)) :=
          sDist_iConvexComb_uniform_swap (fun i j ↦ coneBeta X hXconn m j (q i j))
  · dsimp only [p]
    rw [← hmu, hmu_eq, suspDetVertex_def, pullbackMeas_suspInr_suspMkComb]
    symm
    calc iConvexComb (uniformStdSimplex (ZMod m))
            (fun j ↦ coneBeta X hXconn m j (sMapAct ψ (detAvgRow m q j)))
        = iConvexComb (uniformStdSimplex (ZMod m))
            (fun j ↦ iConvexComb (uniformStdSimplex (ZMod m))
              (fun i ↦ coneBeta X hXconn m j (sMapAct ψ (q i j)))) :=
          iConvexComb_congr fun j _ ↦ by
            rw [detAvgRow_def, sMapAct_iConvexComb,
              (coneBeta X hXconn m j).isAffineMap.map_iConvexComb]
            dsimp only [Function.comp_def]
      _ = iConvexComb (uniformStdSimplex (ZMod m × ZMod m))
            (fun r ↦ coneBeta X hXconn m r.2 (sMapAct ψ (q r.1 r.2))) :=
          sDist_iConvexComb_uniform_swap (fun i j ↦ coneBeta X hXconn m j (sMapAct ψ (q i j)))

/-- Contextuality of `suspDetVertex`: for $m \ge 2$, `suspDetVertex` is a contextual simplicial
distribution on $(\Sigma X, \Delta_{\mathbb{Z}_m})$. -/
theorem isContextual_suspDetVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (hXfg : IsFinitelyGeneratedSSet X) {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (q : ZMod m → ZMod m → sDist X (deltaZMod m))
    (hq_closed : ∀ j : ZMod m, IsClosedVertexSet (fun i ↦ q i j))
    (ιL : lineSSet 3 ⟶ X)
    (φ : ZMod m → ZMod m → (lineSSet 3 ⟶ deltaZMod m))
    (A B : Matrix (Fin 2) (Fin 2) (ZMod m)) (h : ZMod m)
    (hιL : ∀ i j : ZMod m, pullbackMeas ιL (deltaZMod m) (q i j) = detDist (φ i j))
    (hcomp : IsCompleteDetCollectionWith m φ A B h)
    (ψ : X ⟶ deltaZMod m) (hψ_L : ιL ≫ ψ = psiH m h)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2) =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m × ZMod m)) (fun p ↦ q p.1 p.2))) :
    IsContextual (suspDetVertex hXconn q ψ hbal) := by
  have hv := isVertex_suspDetVertex hXconn hXfg q hq_closed ιL φ A B h hιL hcomp ψ hψ_L hbal
  rw [suspDetVertex_def] at hv ⊢
  exact isContextual_of_isVertex_suspMkComb_uniform hXconn hm _ _ _ _ hv

end Papers.arxiv_2412_10963
