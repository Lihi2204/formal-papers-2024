module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Bakirtzis, Michail Savvas, Ruihan
   Zhao, Sandeep Chinchali, Ufuk Topcu, "Reduce, Reuse, Recycle: Categories for Compositional
   Reinforcement Learning", arXiv:2408.13376 (v1), https://arxiv.org/abs/2408.13376, DOI:
   https://doi.org/10.3233/faia240797. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.13376/README.md.
-/

public import Papers.arxiv_2408_13376.Pushout
public import Papers.arxiv_2408_13376.Bellman

/-!
# Zig-Zag Diagrams, Truncation, and Compositional Bellman Optimality

Formalizes Section 4.1 (`\label{zig-zag}`, `\label{Theorem 3}`) of
`manuscript.tex` (`arXiv:2408.13376v1`, CC0 1.0), building on
`Pushout.lean` and `Bellman.lean` under standard Lean axioms.

## Main declarations

- `ZigZagDiagram`, `partialStep`, `partialComposite`, `rightLeg`, `stepSucc`, `partialTrans`,
  `composite`, `compInclusion`: zig-zag diagrams of MDPs, their inductive composite MDP
  $\mathcal{C}_n$, canonical component inclusions, subprocess properties, joint surjectivity, and
  finiteness/measurability transfer.
- `IsForwardMoving`, `maxStage`, `compInclusion_inj_at_maxStage`,
  `exists_compInclusion_g_eq_of_maxStage`, `active_at_maxStage`: forward-moving zig-zag
  diagrams, fiber injectivity, and action-fiber preservation at the maximal active stage.
- `truncate`, `truncateInclusion`, `optValue_truncate_eq`, `paperMonotonicity_tautological`:
  truncated zig-zag diagrams $\mathcal{C}_{[i, n]}$, full-subprocess embedding into
  $\mathcal{C}_n$, and proof that the literal monotonicity equations in `manuscript.tex`
  L355-356 are tautologically identical for every forward-moving diagram.
- `IsActiveState`, `IsComponentMonotonic`, `composedPolicy`, `theorem_zigZag_optimal`: repaired
  componentwise monotonicity hypothesis and optimality of the stitched policy on $\mathcal{C}_n$.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2408.13376v1`):
- Section 4.1 (`\label{zig-zag}`, L325-339): `ZigZagDiagram`, `composite`, `compInclusion`.
- L353-358 (forward-moving and truncation): `IsForwardMoving`, `truncate`, `truncateInclusion`,
  `optValue_truncate_eq`, `paperMonotonicity_tautological`.
- `\label{Theorem 3}` (L370-372): `IsActiveState`, `IsComponentMonotonic`, `composedPolicy`,
  `theorem_zigZag_optimal`.
-/

public section

namespace Papers.arxiv_2408_13376

open CategoryTheory MeasureTheory

attribute [local instance] MDP.measS

universe u v

/-! ### Zig-Zag Diagrams and Inductive Composite MDP -/

section ZigZagConstruction

/-- A zig-zag diagram of MDPs of length $n$, consisting of component MDPs
$\mathcal{M}_0, \dots, \mathcal{M}_n$, overlap MDPs $\mathcal{N}_0, \dots, \mathcal{N}_{n-1}$,
and morphisms $\mathcal{M}_i \leftarrow \mathcal{N}_i \to \mathcal{M}_{i+1}$ where each left
leg $\mathcal{N}_i \to \mathcal{M}_i$ is a subprocess morphism. -/
structure ZigZagDiagram (n : ℕ) : Type (max u v + 1) where
  /-- Component MDPs $\mathcal{M}_0, \dots, \mathcal{M}_n$. -/
  M : Fin (n + 1) → MDP.{u, v}
  /-- Overlap MDPs $\mathcal{N}_0, \dots, \mathcal{N}_{n-1}$. -/
  N : Fin n → MDP.{u, v}
  /-- Left subprocess legs $\mathcal{N}_i \to \mathcal{M}_i$. -/
  left : ∀ i : Fin n, N i ⟶ M i.castSucc
  /-- Right legs $\mathcal{N}_i \to \mathcal{M}_{i+1}$. -/
  right : ∀ i : Fin n, N i ⟶ M i.succ
  /-- Each left leg $\mathcal{N}_i \to \mathcal{M}_i$ is a subprocess morphism. -/
  left_sub : ∀ i : Fin n, IsSubprocessMor (left i)

/-- Inductive construction of the partial composite MDP $\mathcal{C}_k$ together with the right
leg $\mathcal{M}_k \to \mathcal{C}_k$ for $k \le n$. -/
noncomputable def partialStep {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    ∀ (k : ℕ) (hk : k ≤ n), Σ C : MDP.{u, v}, D.M ⟨k, Nat.lt_succ_of_le hk⟩ ⟶ C
  | 0, _ => ⟨D.M ⟨0, Nat.zero_lt_succ n⟩, 𝟙 _⟩
  | k' + 1, hk =>
    let prev := partialStep D k' (Nat.le_of_lt hk)
    let j : Fin n := ⟨k', hk⟩
    let m₁ : D.N j ⟶ prev.1 := D.left j ≫ prev.2
    ⟨pushoutMDP m₁ (D.right j), pushoutMDP.inr m₁ (D.right j)⟩

/-- The $k$-th partial composite MDP $\mathcal{C}_k$ for $k \in \mathrm{Fin}(n + 1)$. -/
noncomputable def partialComposite {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k : Fin (n + 1)) : MDP.{u, v} :=
  (partialStep D k.1 (Nat.le_of_lt_succ k.isLt)).1

/-- Canonical inclusion $\mathcal{M}_k \to \mathcal{C}_k$ at stage $k$. -/
noncomputable def rightLeg {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k : Fin (n + 1)) : D.M k ⟶ partialComposite D k :=
  (partialStep D k.1 (Nat.le_of_lt_succ k.isLt)).2

/-- At stage $0$, `partialComposite D 0` is `D.M 0`. -/
@[simp] lemma partialComposite_zero {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    partialComposite D 0 = D.M 0 := by
  dsimp only [partialComposite, partialStep]; rfl

/-- At stage $0$, the canonical inclusion `rightLeg D 0` is the identity morphism on `D.M 0`. -/
@[simp] lemma rightLeg_zero {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    rightLeg D 0 = eqToHom (congrArg D.M (Fin.ext rfl)) ≫
      eqToHom (partialComposite_zero D).symm := by
  dsimp only [rightLeg, partialComposite, partialStep]; simp; rfl

/-- Transition morphism $\mathcal{C}_{k'} \to \mathcal{C}_{k' + 1}$ for $k' + 1 \le n$. -/
noncomputable def stepSucc {n : ℕ} (D : ZigZagDiagram.{u, v} n) (k' : ℕ) (hk : k' + 1 ≤ n) :
    partialComposite D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ⟶
      partialComposite D ⟨k' + 1, Nat.lt_succ_of_le hk⟩ :=
  let prev := partialStep D k' (Nat.le_of_lt hk)
  let j : Fin n := ⟨k', hk⟩
  pushoutMDP.inl (D.left j ≫ prev.2) (D.right j)

/-- Pushout commutativity at stage $k' + 1 \le n$. -/
@[reassoc]
lemma left_comp_rightLeg_comp_stepSucc {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k' : ℕ) (hk : k' + 1 ≤ n) :
    D.left ⟨k', hk⟩ ≫ rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ≫ stepSucc D k' hk =
      D.right ⟨k', hk⟩ ≫ rightLeg D ⟨k' + 1, Nat.lt_succ_of_le hk⟩ := by
  rw [← Category.assoc]; exact pushoutMDP.condition _ _

/-- Transition morphism $\mathcal{C}_i \to \mathcal{C}_j$ for $i \le j \le n$. -/
noncomputable def partialTrans {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : ℕ) :
    ∀ (j : ℕ) (hij : i ≤ j) (hj : j ≤ n),
      partialComposite D ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩ ⟶
        partialComposite D ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, hij, _ => eqToHom (congrArg (partialComposite D) (Fin.ext (Nat.eq_zero_of_le_zero hij)))
  | j' + 1, hij, hj =>
    if h : i = j' + 1 then eqToHom (congrArg (partialComposite D) (Fin.ext h))
    else partialTrans D i j' (Nat.le_of_lt_succ (lt_of_le_of_ne hij h)) (Nat.le_of_lt hj) ≫
      stepSucc D j' hj

/-- The self-transition $\mathcal{C}_i \to \mathcal{C}_i$ is the identity. -/
@[simp] lemma partialTrans_refl {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : ℕ) (hi : i ≤ n) :
    partialTrans D i i le_rfl hi = 𝟙 _ := by
  cases i with | zero => exact eqToHom_refl _ _ | succ _ => simp [partialTrans]

/-- Unfolding `partialTrans` at a successor step $i \le j' < n$. -/
lemma partialTrans_succ {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (i j' : ℕ) (hij : i ≤ j') (hj : j' + 1 ≤ n) :
    partialTrans D i (j' + 1) (Nat.le_succ_of_le hij) hj =
      partialTrans D i j' hij (Nat.le_of_lt hj) ≫ stepSucc D j' hj := by
  simp [partialTrans, Nat.ne_of_lt (Nat.lt_succ_of_le hij)]

/-- Composition law for `partialTrans`. -/
lemma partialTrans_comp {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    partialTrans D i j hij (hjk.trans hk) ≫ partialTrans D j k hjk hk =
      partialTrans D i k (hij.trans hjk) hk := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp [partialTrans_refl]
  | succ k' ih =>
    by_cases h : j = k' + 1
    · subst h; simp [partialTrans_refl]
    · have hjk' : j ≤ k' := Nat.le_of_lt_succ (lt_of_le_of_ne hjk h)
      rw [partialTrans_succ D j k' hjk' hk, ← Category.assoc,
        ih hjk' (Nat.le_of_lt hk), ← partialTrans_succ D i k' (hij.trans hjk') hk]

/-- Factoring the first step out of `partialTrans` when $i < j$. -/
lemma partialTrans_succ_left {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (i j : ℕ) (hij : i < j) (hj : j ≤ n) :
    partialTrans D i j (Nat.le_of_lt hij) hj =
      stepSucc D i (hij.trans_le hj) ≫ partialTrans D (i + 1) j hij hj := by
  have h1 : partialTrans D i (i + 1) (Nat.le_succ i) (hij.trans_le hj) =
      stepSucc D i (hij.trans_le hj) := by
    rw [partialTrans_succ D i i le_rfl (hij.trans_le hj), partialTrans_refl, Category.id_comp]
  rw [← h1, partialTrans_comp]

/-- The composite MDP $\mathcal{C}_n$ associated with a zig-zag diagram `D`. -/
@[expose] noncomputable def composite {n : ℕ} (D : ZigZagDiagram.{u, v} n) : MDP.{u, v} :=
  partialComposite D (Fin.last n)

/-- Definitional unfolding of `composite`. -/
lemma composite_def {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    composite D = partialComposite D (Fin.last n) := rfl

/-- Canonical inclusion $\mathcal{M}_i \to \mathcal{C}_n$ of each component MDP into the
composite MDP. -/
noncomputable def compInclusion {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) :
    D.M i ⟶ composite D :=
  rightLeg D i ≫ partialTrans D i.1 n (Nat.le_of_lt_succ i.isLt) le_rfl

/-- Definitional unfolding of `compInclusion`. -/
lemma compInclusion_def {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) :
    compInclusion D i =
      rightLeg D i ≫ partialTrans D i.1 n (Nat.le_of_lt_succ i.isLt) le_rfl := by
  unfold compInclusion; rfl

/-- Unfolding `compInclusion` at an index `⟨k, _⟩` without introducing `Fin.val` casts. -/
lemma compInclusion_mk {n : ℕ} (D : ZigZagDiagram.{u, v} n) (k : ℕ) (hk : k ≤ n) :
    compInclusion D ⟨k, Nat.lt_succ_of_le hk⟩ =
      rightLeg D ⟨k, Nat.lt_succ_of_le hk⟩ ≫ partialTrans D k n hk le_rfl := by
  rw [compInclusion_def]

/-- At the final stage `Fin.last n`, `compInclusion` reduces to `rightLeg`. -/
lemma compInclusion_last {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    compInclusion D (Fin.last n) = rightLeg D (Fin.last n) := by
  rw [compInclusion_def]
  change rightLeg D (Fin.last n) ≫ partialTrans D n n le_rfl le_rfl = _
  rw [partialTrans_refl]; exact Category.comp_id _

private lemma isSubprocessMor_rightLeg_aux {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    ∀ (k : ℕ) (hk : k ≤ n), IsSubprocessMor (rightLeg D ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => by
    dsimp only [rightLeg, partialStep]; exact isSubprocessMor_iff.mpr ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  | k' + 1, hk => isSubprocessMor_pushoutMDP_inr _ _
      ((D.left_sub ⟨k', hk⟩).comp (isSubprocessMor_rightLeg_aux D k' (Nat.le_of_lt hk)))

/-- Every right leg $\mathcal{M}_k \to \mathcal{C}_k$ is a subprocess morphism. -/
theorem isSubprocessMor_rightLeg {n : ℕ} (D : ZigZagDiagram.{u, v} n) (k : Fin (n + 1)) :
    IsSubprocessMor (rightLeg D k) := isSubprocessMor_rightLeg_aux D k.1 (Nat.le_of_lt_succ k.isLt)

/-- Every step transition $\mathcal{C}_{k'} \to \mathcal{C}_{k'+1}$ is a subprocess morphism
when the right overlap leg $\mathcal{N}_{k'} \to \mathcal{M}_{k'+1}$ is a subprocess morphism. -/
theorem isSubprocessMor_stepSucc {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k' : ℕ) (hk : k' + 1 ≤ n) (hright : IsSubprocessMor (D.right ⟨k', hk⟩)) :
    IsSubprocessMor (stepSucc D k' hk) :=
  isSubprocessMor_pushoutMDP_inl _ _ hright

/-- Every partial composite transition $\mathcal{C}_i \to \mathcal{C}_j$ is a subprocess
morphism when all right overlap legs $\mathcal{N}_k \to \mathcal{M}_{k+1}$ are subprocess
morphisms. -/
theorem isSubprocessMor_partialTrans {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hright : ∀ k : Fin n, IsSubprocessMor (D.right k))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : IsSubprocessMor (partialTrans D i j hij hj) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    rw [partialTrans_refl]; exact isSubprocessMor_of_isIso _
  | succ j' ih =>
    by_cases h : i = j' + 1
    · subst h; rw [partialTrans_refl]; exact isSubprocessMor_of_isIso _
    · have hij' : i ≤ j' := Nat.le_of_lt_succ (lt_of_le_of_ne hij h)
      rw [partialTrans_succ D i j' hij' hj]
      exact (ih hij' (Nat.le_of_lt hj)).comp
        (isSubprocessMor_stepSucc D j' hj (hright ⟨j', hj⟩))

/-- Every component inclusion $\mathcal{M}_i \to \mathcal{C}_n$ is a subprocess morphism when
all right overlap legs $\mathcal{N}_k \to \mathcal{M}_{k+1}$ are subprocess morphisms. -/
theorem isSubprocessMor_compInclusion {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hright : ∀ k : Fin n, IsSubprocessMor (D.right k)) (i : Fin (n + 1)) :
    IsSubprocessMor (compInclusion D i) :=
  (isSubprocessMor_rightLeg D i).comp
    (isSubprocessMor_partialTrans D hright i.1 n (Nat.le_of_lt_succ i.isLt) le_rfl)

/-- Each zig-zag span commutes into the composite MDP $\mathcal{C}_n$. -/
@[reassoc]
theorem compInclusion_zig_zag {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin n) :
    D.left i ≫ compInclusion D i.castSucc = D.right i ≫ compInclusion D i.succ := by
  have hsq : D.left i ≫ rightLeg D i.castSucc ≫ stepSucc D i.1 i.isLt =
      D.right i ≫ rightLeg D i.succ := left_comp_rightLeg_comp_stepSucc D i.1 i.isLt
  change D.left i ≫ rightLeg D i.castSucc ≫ partialTrans D i.1 n (Nat.le_of_lt i.isLt) le_rfl =
    D.right i ≫ rightLeg D i.succ ≫ partialTrans D (i.1 + 1) n i.isLt le_rfl
  rw [partialTrans_succ_left D i.1 n i.isLt le_rfl,
    ← Category.assoc (rightLeg D i.castSucc), ← Category.assoc (D.left i), hsq, Category.assoc]

private theorem jointly_surjective_partialComposite_S {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    ∀ (k : ℕ) (hk : k ≤ n) (s : (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).S),
      ∃ (i : ℕ) (hi : i ≤ k) (sᵢ : (D.M ⟨i, Nat.lt_succ_of_le (hi.trans hk)⟩).S),
        (rightLeg D ⟨i, Nat.lt_succ_of_le (hi.trans hk)⟩ ≫ partialTrans D i k hi hk).f sᵢ = s
  | 0, _, s => ⟨0, le_rfl, s, by
      rw [partialTrans_refl, Category.comp_id]; dsimp only [rightLeg, partialStep]; rfl⟩
  | k' + 1, hk, s => by
    rcases pushoutMDP_jointly_surjective_S _ _ s with ⟨s', hs'⟩ | ⟨s₂, hs₂⟩
    · obtain ⟨i, hi, sᵢ, hsᵢ⟩ := jointly_surjective_partialComposite_S D k' (Nat.le_of_lt hk) s'
      refine ⟨i, Nat.le_succ_of_le hi, sᵢ, ?_⟩
      rw [partialTrans_succ D i k' hi hk, ← Category.assoc, MDP.comp_f_apply, hsᵢ]; exact hs'
    · exact ⟨k' + 1, le_rfl, s₂, by rw [partialTrans_refl, Category.comp_id]; exact hs₂⟩

/-- Every state in $\mathcal{C}_n$ lies in the image of some component inclusion
$\mathcal{M}_i \to \mathcal{C}_n$. -/
theorem jointly_surjective_compInclusion_S {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (s : (composite D).S) :
    ∃ (i : Fin (n + 1)) (sᵢ : (D.M i).S), (compInclusion D i).f sᵢ = s := by
  obtain ⟨i, hi, sᵢ, hsᵢ⟩ := jointly_surjective_partialComposite_S D n le_rfl s
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, sᵢ, hsᵢ⟩

private theorem jointly_surjective_partialComposite_A {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).A),
      ∃ (i : ℕ) (hi : i ≤ k) (aᵢ : (D.M ⟨i, Nat.lt_succ_of_le (hi.trans hk)⟩).A),
        (rightLeg D ⟨i, Nat.lt_succ_of_le (hi.trans hk)⟩ ≫ partialTrans D i k hi hk).g aᵢ = a
  | 0, _, a => ⟨0, le_rfl, a, by
      rw [partialTrans_refl, Category.comp_id]; dsimp only [rightLeg, partialStep]; rfl⟩
  | k' + 1, hk, a => by
    rcases pushoutMDP_jointly_surjective_A _ _ a with ⟨a', ha'⟩ | ⟨a₂, ha₂⟩
    · obtain ⟨i, hi, aᵢ, haᵢ⟩ := jointly_surjective_partialComposite_A D k' (Nat.le_of_lt hk) a'
      refine ⟨i, Nat.le_succ_of_le hi, aᵢ, ?_⟩
      rw [partialTrans_succ D i k' hi hk, ← Category.assoc, MDP.comp_g_apply, haᵢ]; exact ha'
    · exact ⟨k' + 1, le_rfl, a₂, by rw [partialTrans_refl, Category.comp_id]; exact ha₂⟩

/-- Every action in $\mathcal{C}_n$ lies in the image of some component inclusion
$\mathcal{M}_i \to \mathcal{C}_n$. -/
theorem jointly_surjective_compInclusion_A {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (a : (composite D).A) :
    ∃ (i : Fin (n + 1)) (aᵢ : (D.M i).A), (compInclusion D i).g aᵢ = a := by
  obtain ⟨i, hi, aᵢ, haᵢ⟩ := jointly_surjective_partialComposite_A D n le_rfl a
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, aᵢ, haᵢ⟩

private theorem finite_partialComposite_S {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i, Finite (D.M i).S] :
    ∀ (k : ℕ) (hk : k ≤ n), Finite (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).S
  | 0, _ => by dsimp only [partialComposite, partialStep]; infer_instance
  | k' + 1, hk =>
    have : Finite (partialStep D k' (Nat.le_of_lt hk)).1.S :=
      finite_partialComposite_S D k' (Nat.le_of_lt hk)
    Finite.of_surjective _ Quot.mk_surjective

/-- Finite component state spaces induce a `Fintype` structure on `(composite D).S`. -/
@[instance_reducible]
noncomputable def fintype_composite_S {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i : Fin (n + 1), Fintype (D.M i).S] : Fintype (composite D).S :=
  have : Finite (composite D).S := finite_partialComposite_S D n le_rfl
  Fintype.ofFinite _

private theorem finite_partialComposite_A {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i, Finite (D.M i).A] :
    ∀ (k : ℕ) (hk : k ≤ n), Finite (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).A
  | 0, _ => by dsimp only [partialComposite, partialStep]; infer_instance
  | k' + 1, hk =>
    have : Finite (partialStep D k' (Nat.le_of_lt hk)).1.A :=
      finite_partialComposite_A D k' (Nat.le_of_lt hk)
    Finite.of_surjective _ Quot.mk_surjective

/-- Finite component action spaces induce a `Fintype` structure on `(composite D).A`. -/
@[instance_reducible]
noncomputable def fintype_composite_A {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i : Fin (n + 1), Fintype (D.M i).A] : Fintype (composite D).A :=
  have : Finite (composite D).A := finite_partialComposite_A D n le_rfl
  Fintype.ofFinite _

private theorem countable_and_measurableSingletonClass_partialComposite {n : ℕ}
    (D : ZigZagDiagram.{u, v} n) [∀ i, Countable (D.M i).S]
    [∀ i, MeasurableSingletonClass (D.M i).S] :
    ∀ (k : ℕ) (hk : k ≤ n),
      Countable (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).S ∧
        MeasurableSingletonClass (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).S
  | 0, _ => by
    change Countable (D.M ⟨0, Nat.zero_lt_succ n⟩).S ∧
      MeasurableSingletonClass (D.M ⟨0, Nat.zero_lt_succ n⟩).S
    exact ⟨inferInstance, inferInstance⟩
  | k' + 1, hk =>
    let prev := countable_and_measurableSingletonClass_partialComposite D k' (Nat.le_of_lt hk)
    have : Countable (partialStep D k' (Nat.le_of_lt hk)).1.S := prev.1
    have : MeasurableSingletonClass (partialStep D k' (Nat.le_of_lt hk)).1.S := prev.2
    ⟨Quot.mk_surjective.countable, measurableSingletonClass_pushoutMDP _ _⟩

/-- Countable component state spaces with measurable singletons induce
`MeasurableSingletonClass` on `(composite D).S`. -/
theorem measurableSingletonClass_composite {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i : Fin (n + 1), Countable (D.M i).S]
    [∀ i : Fin (n + 1), MeasurableSingletonClass (D.M i).S] :
    MeasurableSingletonClass (composite D).S :=
  (countable_and_measurableSingletonClass_partialComposite D n le_rfl).2

private theorem surjective_ψ_partialComposite {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hψ : ∀ i : Fin (n + 1), Function.Surjective (D.M i).ψ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Function.Surjective (partialComposite D ⟨k, Nat.lt_succ_of_le hk⟩).ψ
  | 0, _ => hψ ⟨0, Nat.zero_lt_succ n⟩
  | k' + 1, hk => surjective_ψ_pushoutMDP _ _
      (surjective_ψ_partialComposite D hψ k' (Nat.le_of_lt hk)) (hψ ⟨k' + 1, Nat.lt_succ_of_le hk⟩)

/-- Surjectivity of every component projection $\psi_i$ implies surjectivity of
`(composite D).ψ`. -/
theorem surjective_ψ_composite {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hψ : ∀ i : Fin (n + 1), Function.Surjective (D.M i).ψ) :
    Function.Surjective (composite D).ψ :=
  surjective_ψ_partialComposite D hψ n le_rfl

end ZigZagConstruction

/-! ### Forward-Moving Diagrams and Max-Stage Action-Fiber Preservation -/

section ForwardMovingAndMaxStage

/-- A zig-zag diagram is forward-moving if every left overlap leg $\mathcal{N}_i \to
\mathcal{M}_i$ is a full subprocess morphism. -/
def IsForwardMoving {n : ℕ} (D : ZigZagDiagram.{u, v} n) : Prop :=
  ∀ i : Fin n, IsFullSubprocessMor (D.left i)

/-- Definitional unfolding of `IsForwardMoving`. -/
lemma isForwardMoving_def {n : ℕ} (D : ZigZagDiagram.{u, v} n) :
    IsForwardMoving D = (∀ i : Fin n, IsFullSubprocessMor (D.left i)) := by
  unfold IsForwardMoving; rfl

/-- Characterization of `IsForwardMoving`. -/
@[simp, grind =] lemma isForwardMoving_iff {n : ℕ} {D : ZigZagDiagram.{u, v} n} :
    IsForwardMoving D ↔ ∀ i : Fin n, IsFullSubprocessMor (D.left i) := by
  unfold IsForwardMoving; rfl

private theorem isFullSubprocessMor_rightLeg_aux {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) :
    ∀ (k : ℕ) (hk : k ≤ n), IsFullSubprocessMor (rightLeg D ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => by
    dsimp only [rightLeg, partialStep]
    exact isFullSubprocessMor_iff.mpr ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun a _ _ ↦ ⟨a, rfl⟩⟩
  | k' + 1, hk => isFullSubprocessMor_pushoutMDP_inr _ _
      ((hfw ⟨k', hk⟩).comp (isFullSubprocessMor_rightLeg_aux D hfw k' (Nat.le_of_lt hk)))

/-- In a forward-moving zig-zag diagram, every right leg $\mathcal{M}_k \to \mathcal{C}_k$ is
a full subprocess morphism. -/
theorem isFullSubprocessMor_rightLeg {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) (k : Fin (n + 1)) : IsFullSubprocessMor (rightLeg D k) :=
  isFullSubprocessMor_rightLeg_aux D hfw k.1 (Nat.le_of_lt_succ k.isLt)

/-- In a forward-moving zig-zag diagram, the final component inclusion
$\mathcal{M}_n \to \mathcal{C}_n$ is a full subprocess morphism. -/
theorem isFullSubprocessMor_compInclusion_last {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) : IsFullSubprocessMor (compInclusion D (Fin.last n)) := by
  have h : compInclusion D (Fin.last n) = rightLeg D (Fin.last n) := by
    rw [compInclusion_def]
    change rightLeg D (Fin.last n) ≫ partialTrans D n n le_rfl le_rfl = _
    rw [partialTrans_refl]; exact Category.comp_id _
  rw [h]; exact isFullSubprocessMor_rightLeg D hfw (Fin.last n)

/-- The maximal stage index $i \in \{0, \dots, n\}$ whose component MDP $\mathcal{M}_i$ contains
state $s \in S_{\mathcal{C}_n}$. -/
noncomputable def maxStage {n : ℕ} (D : ZigZagDiagram.{u, v} n) (s : (composite D).S) :
    Fin (n + 1) :=
  let _ := Classical.decPred fun i : Fin (n + 1) ↦ s ∈ Set.range (compInclusion D i).f
  (Finset.univ.filter fun i : Fin (n + 1) ↦ s ∈ Set.range (compInclusion D i).f).max' <| by
    obtain ⟨i, sᵢ, hsᵢ⟩ := jointly_surjective_compInclusion_S D s
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sᵢ, hsᵢ⟩⟩

/-- Every state $s \in S_{\mathcal{C}_n}$ lies in the range of `compInclusion D (maxStage D s)`. -/
theorem maxStage_mem_range {n : ℕ} (D : ZigZagDiagram.{u, v} n) (s : (composite D).S) :
    s ∈ Set.range (compInclusion D (maxStage D s)).f := by
  classical
  exact (Finset.mem_filter.mp <| Finset.max'_mem
    (Finset.univ.filter fun i : Fin (n + 1) ↦ s ∈ Set.range (compInclusion D i).f)
    (by obtain ⟨i, sᵢ, hsᵢ⟩ := jointly_surjective_compInclusion_S D s
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sᵢ, hsᵢ⟩⟩)).2

/-- Any stage containing $s$ is bounded above by `maxStage D s`. -/
theorem maxStage_maximal {n : ℕ} (D : ZigZagDiagram.{u, v} n) (s : (composite D).S)
    {j : Fin (n + 1)} (hj : s ∈ Set.range (compInclusion D j).f) : j ≤ maxStage D s := by
  classical
  exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- A state $s \in S_{\mathcal{C}_n}$ has an active preimage at `maxStage D s`: if
`maxStage D s < n`, then its preimage in $\mathcal{M}_{\mathrm{maxStage}(s)}$ lies outside the
overlap $\mathcal{N}_{\mathrm{maxStage}(s)}$. -/
theorem active_at_maxStage {n : ℕ} (D : ZigZagDiagram.{u, v} n) (s : (composite D).S)
    (hi : (maxStage D s).1 < n) {sᵢ : (D.M (maxStage D s)).S}
    (hsᵢ : (compInclusion D (maxStage D s)).f sᵢ = s) :
    sᵢ ∉ Set.range (D.left ⟨(maxStage D s).1, hi⟩).f := by
  rintro ⟨sN, hsN⟩
  let j : Fin n := ⟨(maxStage D s).1, hi⟩
  have hcond := congr_fun (congrArg MDP.Hom.f (compInclusion_zig_zag D j)) sN
  simp only [MDP.comp_f_apply] at hcond
  have hj_lhs : (compInclusion D j.castSucc).f ((D.left j).f sN) = s := by
    change (compInclusion D (maxStage D s)).f ((D.left ⟨(maxStage D s).1, hi⟩).f sN) = s
    rw [hsN, hsᵢ]
  exact Nat.not_succ_le_self (maxStage D s).1
    (maxStage_maximal D s ⟨(D.right j).f sN, hcond.symm.trans hj_lhs⟩)

private lemma pushoutMDP_inl_eq_inl_imp {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (hm₁ : IsSubprocessMor m₁) {x y : M₁.S}
    (h : (pushoutMDP.inl m₁ m₂).f x = (pushoutMDP.inl m₁ m₂).f y) (hne : x ≠ y) :
    x ∈ Set.range m₁.f ∧
      (pushoutMDP.inl m₁ m₂).f x ∈ Set.range (pushoutMDP.inr m₁ m₂).f := by
  have : Mono (↾m₁.f) := (mono_iff_injective (↾m₁.f)).2 (isSubprocessMor_iff.mp hm₁).1
  have h' : (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.f) (↾m₂.f)) (Sum.inl x) :
      Limits.Types.Pushout (↾m₁.f) (↾m₂.f)) =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.f) (↾m₂.f)) (Sum.inl y) := by
    rw [pushoutMDP_inl_f, pushoutMDP_inl_f] at h; exact h
  rw [Limits.Types.Pushout.quot_mk_eq_iff, Limits.Types.Pushout.inl_rel'_inl_iff] at h'
  rcases h' with rfl | ⟨x₀, _, _, hx, _⟩
  · exact (hne rfl).elim
  · change x = m₁.f x₀ at hx
    refine ⟨⟨x₀, hx.symm⟩, m₂.f x₀, ?_⟩
    have hcond := congr_fun (congrArg MDP.Hom.f (pushoutMDP.condition m₁ m₂)) x₀
    simp only [MDP.comp_f_apply] at hcond
    rw [hx, hcond]

private lemma pushoutMDP_inl_mem_range_inr_imp {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (hm₁ : IsSubprocessMor m₁) {x : M₁.S}
    (hx : (pushoutMDP.inl m₁ m₂).f x ∈ Set.range (pushoutMDP.inr m₁ m₂).f) :
    x ∈ Set.range m₁.f := by
  obtain ⟨y, hy⟩ := hx
  have : Mono (↾m₁.f) := (mono_iff_injective (↾m₁.f)).2 (isSubprocessMor_iff.mp hm₁).1
  have heq : Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) x =
      Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) y := by
    rw [pushoutMDP_inl_f, pushoutMDP_inr_f] at hy
    exact hy.symm
  rw [Limits.Types.Pushout.inl_eq_inr_iff] at heq
  obtain ⟨s, hs, _⟩ := heq
  exact ⟨s, hs⟩

/-- A state in $\mathcal{C}_{k'}$ pushed forward by `stepSucc` lies in the range of `rightLeg`
at stage $k' + 1$ iff it lies in the range of `D.left k' ≫ rightLeg D k'`. -/
theorem stepSucc_mem_range_rightLeg_iff {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k' : ℕ) (hk : k' + 1 ≤ n)
    {x : (partialComposite D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).S} :
    (stepSucc D k' hk).f x ∈ Set.range (rightLeg D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f ↔
      x ∈ Set.range (D.left ⟨k', hk⟩ ≫
        rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).f := by
  let j : Fin n := ⟨k', hk⟩
  let m₁ : D.N j ⟶ partialComposite D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
    D.left j ≫ rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩
  have hm₁ : IsSubprocessMor m₁ := (D.left_sub j).comp (isSubprocessMor_rightLeg D _)
  refine ⟨fun hx ↦ pushoutMDP_inl_mem_range_inr_imp m₁ (D.right j) hm₁ hx, ?_⟩
  rintro ⟨sN, hsN⟩
  refine ⟨(D.right j).f sN, ?_⟩
  rw [← hsN, ← MDP.comp_f_apply, ← MDP.comp_f_apply, Category.assoc,
    left_comp_rightLeg_comp_stepSucc D k' hk]

/-- A state in $\mathcal{M}_{k'}$ sent to $\mathcal{C}_{k' + 1}$ lies in the range of
`rightLeg` at stage $k' + 1$ iff it lies in the range of the left overlap leg `D.left k'`. -/
theorem stepSucc_rightLeg_mem_range_rightLeg_iff {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k' : ℕ) (hk : k' + 1 ≤ n)
    (s₀ : (D.M ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).S) :
    (stepSucc D k' hk).f ((rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).f s₀) ∈
        Set.range (rightLeg D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f ↔
      s₀ ∈ Set.range (D.left ⟨k', hk⟩).f := by
  rw [stepSucc_mem_range_rightLeg_iff]
  have hinj := (isSubprocessMor_iff.mp
    (isSubprocessMor_rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)).1
  refine ⟨fun ⟨sN, hsN⟩ ↦ ⟨sN, hinj hsN⟩, fun ⟨sN, hsN⟩ ↦ ⟨sN, by rw [MDP.comp_f_apply, hsN]⟩⟩

private lemma not_mem_range_rightLeg_partialTrans {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (k : ℕ) :
    ∀ (r : ℕ) (hkr : k ≤ r) (hr : r ≤ n)
      (u : (partialComposite D ⟨k, Nat.lt_succ_of_le (hkr.trans hr)⟩).S),
      u ∉ Set.range (rightLeg D ⟨k, Nat.lt_succ_of_le (hkr.trans hr)⟩).f →
        (partialTrans D k r hkr hr).f u ∉
            Set.range (rightLeg D ⟨r, Nat.lt_succ_of_le hr⟩).f ∧
          ∀ w, (partialTrans D k r hkr hr).f u = (partialTrans D k r hkr hr).f w → u = w
  | 0, hkr, _, u, hu => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkr
    rw [partialTrans_refl]
    exact ⟨hu, fun _ hw ↦ hw⟩
  | r' + 1, hkr, hr, u, hu => by
    by_cases h : k = r' + 1
    · subst h
      rw [partialTrans_refl]
      exact ⟨hu, fun _ hw ↦ hw⟩
    · have hkr' : k ≤ r' := Nat.le_of_lt_succ (lt_of_le_of_ne hkr h)
      obtain ⟨hu'_not, hu'_inj⟩ :=
        not_mem_range_rightLeg_partialTrans D k r' hkr' (Nat.le_of_lt hr) u hu
      let j : Fin n := ⟨r', hr⟩
      let prev := partialStep D r' (Nat.le_of_lt hr)
      let m₁ : D.N j ⟶ prev.1 := D.left j ≫ prev.2
      have hm₁ : IsSubprocessMor m₁ := (D.left_sub j).comp
        (isSubprocessMor_rightLeg D ⟨r', Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩)
      have hu'_not_m₁ : (partialTrans D k r' hkr' (Nat.le_of_lt hr)).f u ∉ Set.range m₁.f := by
        rintro ⟨sN, hsN⟩
        exact hu'_not ⟨(D.left j).f sN, hsN⟩
      refine ⟨fun hinr ↦ ?_, fun w hw ↦ ?_⟩
      · rw [partialTrans_succ D k r' hkr' hr, MDP.comp_f_apply] at hinr
        exact hu'_not_m₁ (pushoutMDP_inl_mem_range_inr_imp m₁ (D.right j) hm₁ hinr)
      · rw [partialTrans_succ D k r' hkr' hr, MDP.comp_f_apply, MDP.comp_f_apply] at hw
        by_cases heq : (partialTrans D k r' hkr' (Nat.le_of_lt hr)).f u =
            (partialTrans D k r' hkr' (Nat.le_of_lt hr)).f w
        · exact hu'_inj w heq
        · exact (hu'_not_m₁ (pushoutMDP_inl_eq_inl_imp m₁ (D.right j) hm₁ hw heq).1).elim

private lemma pushout_step_mem_left {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (s : (composite D).S) (k' : ℕ) (hk : k' + 1 ≤ n)
    (x : (partialComposite D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).S)
    (s_succ : (D.M ⟨k' + 1, Nat.lt_succ_of_le hk⟩).S)
    (hx : (partialTrans D (k' + 1) n hk le_rfl).f ((stepSucc D k' hk).f x) = s)
    (hs_succ : (compInclusion D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f s_succ = s) :
    ∃ sN : (D.N ⟨k', hk⟩).S,
      (rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).f
        ((D.left ⟨k', hk⟩).f sN) = x := by
  let j : Fin n := ⟨k', hk⟩
  let prev := partialStep D k' (Nat.le_of_lt hk)
  let m₁ : D.N j ⟶ prev.1 := D.left j ≫ prev.2
  have hm₁ : IsSubprocessMor m₁ := (D.left_sub j).comp
    (isSubprocessMor_rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)
  have hinr : (stepSucc D k' hk).f x ∈
      Set.range (rightLeg D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f := by
    by_contra hnot
    have hinj := (not_mem_range_rightLeg_partialTrans D (k' + 1) n hk le_rfl
      ((stepSucc D k' hk).f x) hnot).2 ((rightLeg D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f s_succ)
    have hRHS : (partialTrans D (k' + 1) n hk le_rfl).f
        ((rightLeg D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f s_succ) = s := by
      rw [← MDP.comp_f_apply, ← compInclusion_def]; exact hs_succ
    exact hnot ⟨s_succ, (hinj (hx.trans hRHS.symm)).symm⟩
  exact pushoutMDP_inl_mem_range_inr_imp m₁ (D.right j) hm₁ hinr

private lemma partialTrans_eq_imp_mem_range {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : ℕ) :
    ∀ (r : ℕ) (hir : i ≤ r) (hr : r ≤ n)
      (z₁ z₂ : (partialComposite D ⟨i, Nat.lt_succ_of_le (hir.trans hr)⟩).S),
      z₁ ≠ z₂ → (partialTrans D i r hir hr).f z₁ = (partialTrans D i r hir hr).f z₂ →
        ∃ (k : ℕ) (hik : i ≤ k) (hkn : k + 1 ≤ r),
          (partialTrans D i (k + 1) (hik.trans (Nat.le_succ k)) (hkn.trans hr)).f z₁ ∈
            Set.range (rightLeg D ⟨k + 1, Nat.lt_succ_of_le (hkn.trans hr)⟩).f
  | 0, hir, _, z₁, z₂, hne, heq => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hir
    rw [partialTrans_refl, MDP.id_f_apply, MDP.id_f_apply] at heq
    exact (hne heq).elim
  | r' + 1, hir, hr, z₁, z₂, hne, heq => by
    by_cases h : i = r' + 1
    · subst h
      rw [partialTrans_refl, MDP.id_f_apply, MDP.id_f_apply] at heq
      exact (hne heq).elim
    · have hir' : i ≤ r' := Nat.le_of_lt_succ (lt_of_le_of_ne hir h)
      by_cases hprev : (partialTrans D i r' hir' (Nat.le_of_lt hr)).f z₁ =
          (partialTrans D i r' hir' (Nat.le_of_lt hr)).f z₂
      · obtain ⟨k, hik, hkr', hk_mem⟩ :=
          partialTrans_eq_imp_mem_range D i r' hir' (Nat.le_of_lt hr) z₁ z₂ hne hprev
        exact ⟨k, hik, Nat.le_succ_of_le hkr', hk_mem⟩
      · rw [partialTrans_succ D i r' hir' hr, MDP.comp_f_apply, MDP.comp_f_apply] at heq
        let j : Fin n := ⟨r', hr⟩
        let prev := partialStep D r' (Nat.le_of_lt hr)
        let m₁ : D.N j ⟶ prev.1 := D.left j ≫ prev.2
        have hm₁ : IsSubprocessMor m₁ := (D.left_sub j).comp
          (isSubprocessMor_rightLeg D ⟨r', Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩)
        have hinr := (pushoutMDP_inl_eq_inl_imp m₁ (D.right j) hm₁ heq hprev).2
        refine ⟨r', hir', le_rfl, ?_⟩
        rw [partialTrans_succ D i r' hir' hr, MDP.comp_f_apply]
        exact hinr

/-- At the maximal stage $i = \mathrm{maxStage}(s)$ containing $s$, the component inclusion
$\mathcal{M}_i \to \mathcal{C}_n$ is injective on the fiber over $s$. -/
theorem compInclusion_inj_at_maxStage {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    {s : (composite D).S} {s₁ s₂ : (D.M (maxStage D s)).S}
    (hs₁ : (compInclusion D (maxStage D s)).f s₁ = s)
    (hs₂ : (compInclusion D (maxStage D s)).f s₂ = s) : s₁ = s₂ := by
  by_contra hne
  have hleg_inj : Function.Injective (rightLeg D (maxStage D s)).f :=
    (isSubprocessMor_iff.mp (isSubprocessMor_rightLeg D (maxStage D s))).1
  have hzne : (rightLeg D (maxStage D s)).f s₁ ≠ (rightLeg D (maxStage D s)).f s₂ :=
    fun h ↦ hne (hleg_inj h)
  have hile : (maxStage D s).1 ≤ n := Nat.le_of_lt_succ (maxStage D s).isLt
  have heq : (partialTrans D (maxStage D s).1 n hile le_rfl).f
        ((rightLeg D (maxStage D s)).f s₁) =
      (partialTrans D (maxStage D s).1 n hile le_rfl).f
        ((rightLeg D (maxStage D s)).f s₂) := by
    change (compInclusion D (maxStage D s)).f s₁ = (compInclusion D (maxStage D s)).f s₂
    exact hs₁.trans hs₂.symm
  obtain ⟨k, hik, hkn, x_k, hx_k⟩ :=
    partialTrans_eq_imp_mem_range D (maxStage D s).1 n hile le_rfl _ _ hzne heq
  have hmem : s ∈ Set.range (compInclusion D ⟨k + 1, Nat.lt_succ_of_le hkn⟩).f := by
    refine ⟨x_k, ?_⟩
    rw [compInclusion_def, MDP.comp_f_apply, hx_k, ← MDP.comp_f_apply,
      partialTrans_comp D (maxStage D s).1 (k + 1) n (hik.trans (Nat.le_succ k)) hkn le_rfl]
    change (compInclusion D (maxStage D s)).f s₁ = s
    exact hs₁
  exact Nat.not_succ_le_self (maxStage D s).1
    (Nat.le_trans (Nat.succ_le_succ hik) (maxStage_maximal D s hmem))

private lemma mem_range_compInclusion_of_le {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (s : (composite D).S) {j k m : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) (hm : m ≤ n)
    (hj : s ∈ Set.range (compInclusion D ⟨j, Nat.lt_succ_of_le (hjk.trans (hkm.trans hm))⟩).f)
    (hm_mem : s ∈ Set.range (compInclusion D ⟨m, Nat.lt_succ_of_le hm⟩).f) :
    s ∈ Set.range (compInclusion D ⟨k, Nat.lt_succ_of_le (hkm.trans hm)⟩).f := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm; exact hm_mem
  | succ m' ih =>
    by_cases hkm_eq : k = m' + 1
    · subst hkm_eq; exact hm_mem
    · have hkm' : k ≤ m' := Nat.le_of_lt_succ (lt_of_le_of_ne hkm hkm_eq)
      obtain ⟨sⱼ, hsⱼ⟩ := hj; obtain ⟨sₘ, hsₘ⟩ := hm_mem
      have hx : (partialTrans D (m' + 1) n hm le_rfl).f ((stepSucc D m' hm).f
          ((partialTrans D j m' (hjk.trans hkm') (Nat.le_of_lt hm)).f
            ((rightLeg D ⟨j, Nat.lt_succ_of_le (hjk.trans (hkm.trans hm))⟩).f sⱼ))) = s := by
        rw [← MDP.comp_f_apply, ← MDP.comp_f_apply, ← MDP.comp_f_apply,
          ← partialTrans_succ_left D m' n hm le_rfl,
          partialTrans_comp D j m' n (hjk.trans hkm') (Nat.le_of_lt hm) le_rfl,
          ← compInclusion_def]; exact hsⱼ
      obtain ⟨sN, hsN⟩ := pushout_step_mem_left D s m' hm _ sₘ hx hsₘ
      have hm_eq : (compInclusion D ⟨m', Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩).f
          ((D.left ⟨m', hm⟩).f sN) = s := by
        rw [compInclusion_def, MDP.comp_f_apply, hsN,
          partialTrans_succ_left D m' n hm le_rfl, MDP.comp_f_apply, hx]
      exact ih hkm' (Nat.le_of_lt hm) ⟨sⱼ, hsⱼ⟩ ⟨(D.left ⟨m', hm⟩).f sN, hm_eq⟩

private lemma push_action_step {n : ℕ} (D : ZigZagDiagram.{u, v} n) (hfw : IsForwardMoving D)
    (s : (composite D).S) (a : (composite D).A) (ha : (composite D).ψ a = s)
    (k' : ℕ) (hk : k' + 1 ≤ n)
    (a_k : (D.M ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).A)
    (ha_k : (compInclusion D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).g a_k = a)
    (hs_succ : s ∈ Set.range (compInclusion D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).f) :
    ∃ a_succ : (D.M ⟨k' + 1, Nat.lt_succ_of_le hk⟩).A,
      (compInclusion D ⟨k' + 1, Nat.lt_succ_of_le hk⟩).g a_succ = a := by
  obtain ⟨s_succ, hs_succ⟩ := hs_succ
  let s_k := (D.M ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).ψ a_k
  have hx : (partialTrans D (k' + 1) n hk le_rfl).f ((stepSucc D k' hk).f
      ((rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).f s_k)) = s := by
    rw [← MDP.comp_f_apply, ← MDP.comp_f_apply, ← partialTrans_succ_left D k' n hk le_rfl,
      ← compInclusion_def, ← MDP.compat_ψ_apply, ha_k, ha]
  obtain ⟨sN, hsN⟩ := pushout_step_mem_left D s k' hk _ s_succ hx hs_succ
  have hright_inj : Function.Injective (rightLeg D ⟨k', Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩).f :=
    (isSubprocessMor_iff.mp (isSubprocessMor_rightLeg D _)).1
  obtain ⟨aN, haN⟩ := (isFullSubprocessMor_iff.mp (hfw ⟨k', hk⟩)).2 a_k sN (hright_inj hsN).symm
  refine ⟨(D.right ⟨k', hk⟩).g aN, ?_⟩
  have hcond := congr_fun (congrArg MDP.Hom.g (compInclusion_zig_zag D ⟨k', hk⟩)) aN
  simp only [MDP.comp_g_apply] at hcond
  change (compInclusion D (⟨k', hk⟩ : Fin n).succ).g ((D.right ⟨k', hk⟩).g aN) = a
  rw [← hcond, haN]; exact ha_k

/-- In a forward-moving zig-zag diagram, every action available in $\mathcal{C}_n$ at state $s$
is already present in the maximal stage component $\mathcal{M}_{\mathrm{maxStage}(s)}$. -/
theorem exists_compInclusion_g_eq_of_maxStage {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) (s : (composite D).S) (a : (composite D).A)
    (ha : (composite D).ψ a = s) :
    ∃ aᵢ : (D.M (maxStage D s)).A, (compInclusion D (maxStage D s)).g aᵢ = a := by
  obtain ⟨j, aⱼ, haⱼ⟩ := jointly_surjective_compInclusion_A D a
  have hj_mem : s ∈ Set.range (compInclusion D j).f :=
    ⟨(D.M j).ψ aⱼ, by rw [← MDP.compat_ψ_apply, haⱼ, ha]⟩
  have hm_le : (maxStage D s).1 ≤ n := Nat.le_of_lt_succ (maxStage D s).isLt
  have hpush : ∀ (k : ℕ) (hjk : j.1 ≤ k) (hkm : k ≤ (maxStage D s).1),
      ∃ aₖ : (D.M ⟨k, Nat.lt_succ_of_le (hkm.trans hm_le)⟩).A,
        (compInclusion D ⟨k, Nat.lt_succ_of_le (hkm.trans hm_le)⟩).g aₖ = a := by
    intro k hjk hkm
    induction k with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (Nat.eq_zero_of_le_zero hjk)
      exact ⟨hj0 ▸ aⱼ, by subst hj0; exact haⱼ⟩
    | succ k' ih =>
      by_cases hj_eq : j.1 = k' + 1
      · have hj_fin : j = ⟨k' + 1, Nat.lt_succ_of_le (hkm.trans hm_le)⟩ := Fin.ext hj_eq
        exact ⟨hj_fin ▸ aⱼ, by subst hj_fin; exact haⱼ⟩
      · have hjk' : j.1 ≤ k' := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hj_eq)
        obtain ⟨a_k', ha_k'⟩ := ih hjk' (Nat.le_of_lt hkm)
        exact push_action_step D hfw s a ha k' (hkm.trans hm_le) a_k' ha_k'
          (mem_range_compInclusion_of_le D s hjk hkm hm_le hj_mem (maxStage_mem_range D s))
  exact hpush (maxStage D s).1 (maxStage_maximal D s hj_mem) le_rfl

end ForwardMovingAndMaxStage

/-! ### Truncation and Tautological Literal Monotonicity (L355–356) -/

section TruncationAndLiteralMonotonicity

/-- Truncated zig-zag diagram $\mathcal{M}_i \leftarrow \mathcal{N}_i \to \dots \to
\mathcal{M}_n$ of length $n - i$. -/
@[expose] def truncate {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) :
    ZigZagDiagram.{u, v} (n - i.1) where
  M j := D.M ⟨i.1 + j.1, by omega⟩
  N j := D.N ⟨i.1 + j.1, by omega⟩
  left j := D.left ⟨i.1 + j.1, by omega⟩
  right j := D.right ⟨i.1 + j.1, by omega⟩
  left_sub j := D.left_sub ⟨i.1 + j.1, by omega⟩

/-- Truncation preserves the forward-moving property. -/
theorem isForwardMoving_truncate {n : ℕ} {D : ZigZagDiagram.{u, v} n}
    (hfw : IsForwardMoving D) (i : Fin (n + 1)) : IsForwardMoving (truncate D i) :=
  fun j ↦ hfw ⟨i.1 + j.1, by omega⟩

private noncomputable def pushoutMDP_map_eq {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁')
    {m₁' : M₃ ⟶ M₁'} (hm₁ : m₁ ≫ h₁ = m₁') {m₂' : M₃ ⟶ M₂} (hm₂ : m₂ = m₂') :
    pushoutMDP m₁ m₂ ⟶ pushoutMDP m₁' m₂' := hm₁ ▸ hm₂ ▸ pushoutMDP_map m₁ m₂ h₁

private lemma inl_comp_pushoutMDP_map_eq {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁')
    {m₁' : M₃ ⟶ M₁'} (hm₁ : m₁ ≫ h₁ = m₁') {m₂' : M₃ ⟶ M₂} (hm₂ : m₂ = m₂') :
    pushoutMDP.inl m₁ m₂ ≫ pushoutMDP_map_eq m₁ m₂ h₁ hm₁ hm₂ =
      h₁ ≫ pushoutMDP.inl m₁' m₂' := by subst hm₁ hm₂; exact inl_comp_pushoutMDP_map m₁ m₂ h₁

private lemma inr_comp_pushoutMDP_map_eq {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁')
    {m₁' : M₃ ⟶ M₁'} (hm₁ : m₁ ≫ h₁ = m₁') {m₂' : M₃ ⟶ M₂} (hm₂ : m₂ = m₂') :
    pushoutMDP.inr m₁ m₂ ≫ pushoutMDP_map_eq m₁ m₂ h₁ hm₁ hm₂ =
      pushoutMDP.inr m₁' m₂' := by subst hm₁ hm₂; exact inr_comp_pushoutMDP_map m₁ m₂ h₁

private theorem isFullSubprocessMor_pushoutMDP_map_eq {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) {h₁ : M₁ ⟶ M₁'}
    {m₁' : M₃ ⟶ M₁'} (hm₁ : m₁ ≫ h₁ = m₁') {m₂' : M₃ ⟶ M₂} (hm₂ : m₂ = m₂')
    (hh₁ : IsFullSubprocessMor h₁) :
    IsFullSubprocessMor (pushoutMDP_map_eq m₁ m₂ h₁ hm₁ hm₂) := by
  subst hm₁ hm₂; exact isFullSubprocessMor_pushoutMDP_map m₁ m₂ hh₁

private noncomputable def truncStepData {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n - i.1),
      { h : partialComposite (truncate D i) ⟨k, Nat.lt_succ_of_le hk⟩ ⟶
          partialComposite D ⟨i.1 + k, by omega⟩ //
        rightLeg (truncate D i) ⟨k, Nat.lt_succ_of_le hk⟩ ≫ h =
          rightLeg D ⟨i.1 + k, by omega⟩ }
  | 0, _ => ⟨rightLeg D i, by
      dsimp only [rightLeg, partialComposite, partialStep, truncate]; rw [Category.id_comp]; rfl⟩
  | k' + 1, hk =>
    let prev := truncStepData D i k' (Nat.le_of_lt hk)
    let j : Fin (n - i.1) := ⟨k', hk⟩
    let jD : Fin n := ⟨i.1 + k', by omega⟩
    let m₁T := (truncate D i).left j ≫ rightLeg (truncate D i) j.castSucc
    have hm₁ : m₁T ≫ prev.1 = D.left jD ≫ rightLeg D jD.castSucc := by
      dsimp only [m₁T, truncate]; rw [Category.assoc]; exact congrArg (D.left jD ≫ ·) prev.2
    ⟨pushoutMDP_map_eq m₁T ((truncate D i).right j) prev.1 hm₁ rfl,
      inr_comp_pushoutMDP_map_eq m₁T ((truncate D i).right j) prev.1 hm₁ rfl⟩

/-- Inductive comparison morphism from the $k$-th stage of `truncate D i` to stage $i + k$ of
`D`. -/
noncomputable def truncStep {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1))
    (k : ℕ) (hk : k ≤ n - i.1) :
    partialComposite (truncate D i) ⟨k, Nat.lt_succ_of_le hk⟩ ⟶
      partialComposite D ⟨i.1 + k, by omega⟩ := (truncStepData D i k hk).1

/-- Compatibility of `truncStep` with `rightLeg`. -/
@[reassoc]
lemma rightLeg_comp_truncStep {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1))
    (k : ℕ) (hk : k ≤ n - i.1) :
    rightLeg (truncate D i) ⟨k, Nat.lt_succ_of_le hk⟩ ≫ truncStep D i k hk =
      rightLeg D ⟨i.1 + k, by omega⟩ := (truncStepData D i k hk).2

private lemma stepSucc_comp_truncStep {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1))
    (k' : ℕ) (hk : k' + 1 ≤ n - i.1) :
    stepSucc (truncate D i) k' hk ≫ truncStep D i (k' + 1) hk =
      truncStep D i k' (Nat.le_of_lt hk) ≫ stepSucc D (i.1 + k') (by omega) :=
  inl_comp_pushoutMDP_map_eq _ _ _ _ _

private theorem isFullSubprocessMor_truncStep {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) (i : Fin (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n - i.1), IsFullSubprocessMor (truncStep D i k hk)
  | 0, _ => isFullSubprocessMor_rightLeg D hfw i
  | k' + 1, hk => by
    dsimp only [truncStep, truncStepData]
    exact isFullSubprocessMor_pushoutMDP_map_eq _ _ _ _
      (isFullSubprocessMor_truncStep D hfw i k' (Nat.le_of_lt hk))

private lemma partialTrans_comp_truncStep {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1))
    (j : ℕ) :
    ∀ (k : ℕ) (hjk : j ≤ k) (hk : k ≤ n - i.1),
      partialTrans (truncate D i) j k hjk hk ≫ truncStep D i k hk =
        truncStep D i j (hjk.trans hk) ≫
          partialTrans D (i.1 + j) (i.1 + k) (Nat.add_le_add_left hjk i.1) (by omega)
  | 0, hjk, _ => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    rw [partialTrans_refl, partialTrans_refl, Category.id_comp, Category.comp_id]
  | k' + 1, hjk, hk => by
    by_cases h : j = k' + 1
    · subst h; rw [partialTrans_refl, partialTrans_refl, Category.id_comp, Category.comp_id]
    · have hjk' : j ≤ k' := Nat.le_of_lt_succ (lt_of_le_of_ne hjk h)
      rw [partialTrans_succ (truncate D i) j k' hjk' hk, Category.assoc,
        stepSucc_comp_truncStep D i k' hk, ← Category.assoc,
        partialTrans_comp_truncStep D i j k' hjk' (Nat.le_of_lt hk), Category.assoc,
        ← partialTrans_succ D (i.1 + j) (i.1 + k') (Nat.add_le_add_left hjk' i.1) (by omega)]
      rfl

private lemma partialTrans_comp_eqToHom {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (a b b' : ℕ) (hab : a ≤ b) (hb : b ≤ n) (hb' : b' ≤ n) (hbb' : b = b') :
    partialTrans D a b hab hb ≫ eqToHom (congrArg (partialComposite D) (Fin.ext hbb')) =
      partialTrans D a b' (hbb' ▸ hab) hb' := by subst hbb'; simp

private lemma isFullSubprocessMor_eqToHom {M₁ M₂ : MDP.{u, v}} (h : M₁ = M₂) :
    IsFullSubprocessMor (eqToHom h) := by
  subst h; rw [eqToHom_refl]; exact isFullSubprocessMor_of_isIso (𝟙 M₁)

/-- Canonical inclusion morphism $\mathcal{C}_{[i, n]} \to \mathcal{C}_n$ from the composite of
the truncated zig-zag diagram into $\mathcal{C}_n$. -/
noncomputable def truncateInclusion {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (i : Fin (n + 1)) : composite (truncate D i) ⟶ composite D :=
  truncStep D i (n - i.1) le_rfl ≫
    eqToHom (congrArg (partialComposite D)
      (Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))))

/-- In a forward-moving zig-zag diagram, `truncateInclusion D i` is a full subprocess
morphism. -/
theorem isFullSubprocessMor_truncateInclusion {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) (i : Fin (n + 1)) :
    IsFullSubprocessMor (truncateInclusion D i) := by
  rw [truncateInclusion]
  exact (isFullSubprocessMor_truncStep D hfw i (n - i.1) le_rfl).comp
    (isFullSubprocessMor_eqToHom _)

/-- Compatibility of component inclusions under `truncateInclusion D i`. -/
@[reassoc]
theorem compInclusion_truncate_comp_truncateInclusion {n : ℕ}
    (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) (j : Fin (n - i.1 + 1)) :
    compInclusion (truncate D i) j ≫ truncateInclusion D i =
      compInclusion D ⟨i.1 + j.1, by omega⟩ := by
  have hjle : j.1 ≤ n - i.1 := Nat.le_of_lt_succ j.isLt
  have hile : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
  dsimp only [compInclusion, truncateInclusion, composite, Fin.last]
  rw [Category.assoc, ← Category.assoc (partialTrans (truncate D i) _ _ _ _),
    partialTrans_comp_truncStep D i j.1 (n - i.1) hjle le_rfl, Category.assoc,
    partialTrans_comp_eqToHom D (i.1 + j.1) (i.1 + (n - i.1)) n _ _ _ (Nat.add_sub_of_le hile),
    ← Category.assoc, rightLeg_comp_truncStep D i j.1 hjle]; rfl

/-- In a forward-moving zig-zag diagram, the optimal value function on $\mathcal{C}_n$ restricts
to the optimal value function on the truncated composite $\mathcal{C}_{[i, n]}$. -/
theorem optValue_truncate_eq {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ k : Fin (n + 1), Fintype (D.M k).S] [∀ k : Fin (n + 1), MeasurableSingletonClass (D.M k).S]
    [∀ k : Fin (n + 1), Fintype (D.M k).A] (hψ : ∀ k : Fin (n + 1), Function.Surjective (D.M k).ψ)
    (hfw : IsForwardMoving D) (i : Fin (n + 1)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    @optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
        (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁ ∘
        (truncateInclusion D i).f =
      @optValue (composite (truncate D i))
        (@fintype_composite_S _ (truncate D i) fun j ↦
          (inferInstance : Fintype (D.M ⟨i.1 + j.1, by omega⟩).S))
        (@fintype_composite_A _ (truncate D i) fun j ↦
          (inferInstance : Fintype (D.M ⟨i.1 + j.1, by omega⟩).A))
        (surjective_ψ_composite (truncate D i) fun j ↦ hψ ⟨i.1 + j.1, by omega⟩)
        (@measurableSingletonClass_composite _ (truncate D i)
          (fun j ↦ (inferInstance : Countable (D.M ⟨i.1 + j.1, by omega⟩).S))
          (fun j ↦ (inferInstance : MeasurableSingletonClass (D.M ⟨i.1 + j.1, by omega⟩).S)))
        γ hγ₀ hγ₁ :=
  @optValue_comp_eq_of_isFullSubprocessMor (composite (truncate D i)) (composite D)
    (@fintype_composite_S _ (truncate D i) fun j ↦
      (inferInstance : Fintype (D.M ⟨i.1 + j.1, by omega⟩).S))
    (@measurableSingletonClass_composite _ (truncate D i)
      (fun j ↦ (inferInstance : Countable (D.M ⟨i.1 + j.1, by omega⟩).S))
      (fun j ↦ (inferInstance : MeasurableSingletonClass (D.M ⟨i.1 + j.1, by omega⟩).S)))
    (fintype_composite_S D) (measurableSingletonClass_composite D)
    (@fintype_composite_A _ (truncate D i) fun j ↦
      (inferInstance : Fintype (D.M ⟨i.1 + j.1, by omega⟩).A))
    (fintype_composite_A D)
    (surjective_ψ_composite (truncate D i) fun j ↦ hψ ⟨i.1 + j.1, by omega⟩)
    (surjective_ψ_composite D hψ)
    (truncateInclusion D i) (isFullSubprocessMor_truncateInclusion D hfw i) γ hγ₀ hγ₁

/-- In a forward-moving zig-zag diagram, for every stage $i$, every state $s \in S_i$, and
every action $a \in \psi_i^{-1}(s)$, the Bellman action evaluations against
$v_\star^{\mathcal{C}_n}$ and against the truncated composite $v_\star^{\mathcal{C}_{[i, n]}}$
coincide identically. -/
theorem paperMonotonicity_tautological {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ k : Fin (n + 1), Fintype (D.M k).S] [∀ k : Fin (n + 1), MeasurableSingletonClass (D.M k).S]
    [∀ k : Fin (n + 1), Fintype (D.M k).A] (hψ : ∀ k : Fin (n + 1), Function.Surjective (D.M k).ψ)
    (hfw : IsForwardMoving D) (i : Fin (n + 1)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : (D.M i).S) (a : ActionAt (D.M i) s) :
    bellmanActionVal (D.M i) γ
        (@optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
          (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁ ∘
          (compInclusion D i).f) a.1 =
      bellmanActionVal (D.M i) γ
        (@optValue (composite (truncate D i))
          (@fintype_composite_S _ (truncate D i) fun j ↦
            (inferInstance : Fintype (D.M ⟨i.1 + j.1, by omega⟩).S))
          (@fintype_composite_A _ (truncate D i) fun j ↦
            (inferInstance : Fintype (D.M ⟨i.1 + j.1, by omega⟩).A))
          (surjective_ψ_composite (truncate D i) fun j ↦ hψ ⟨i.1 + j.1, by omega⟩)
          (@measurableSingletonClass_composite _ (truncate D i)
            (fun j ↦ (inferInstance : Countable (D.M ⟨i.1 + j.1, by omega⟩).S))
            (fun j ↦ (inferInstance : MeasurableSingletonClass (D.M ⟨i.1 + j.1, by omega⟩).S)))
          γ hγ₀ hγ₁ ∘
          (compInclusion (truncate D i) ⟨0, Nat.zero_lt_succ (n - i.1)⟩).f) a.1 := by
  symm
  refine congrArg (fun v : (D.M i).S → ℝ ↦ bellmanActionVal (D.M i) γ v a.1) ?_
  rw [← optValue_truncate_eq D hψ hfw i hγ₀ hγ₁]
  funext x
  change (@optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
      (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁)
      ((compInclusion (truncate D i) ⟨0, Nat.zero_lt_succ (n - i.1)⟩ ≫
        truncateInclusion D i).f x) = _
  rw [compInclusion_truncate_comp_truncateInclusion]; rfl

end TruncationAndLiteralMonotonicity

/-! ### Componentwise Monotonicity and Stitched Policy Optimality -/

section CompositionalOptimality

/-- A state $s \in S_i$ is active at stage $i$ if either $i = n$ or $s$ does not lie in the image
of $\mathcal{N}_i \to \mathcal{M}_i$ (so the stitched policy acts via $\pi_i$ at $s$). -/
def IsActiveState {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) (s : (D.M i).S) :
    Prop := ∀ hi : i.1 < n, s ∉ Set.range (D.left ⟨i.1, hi⟩).f

/-- Definitional unfolding of `IsActiveState`. -/
lemma isActiveState_def {n : ℕ} (D : ZigZagDiagram.{u, v} n) (i : Fin (n + 1)) (s : (D.M i).S) :
    IsActiveState D i s = (∀ hi : i.1 < n, s ∉ Set.range (D.left ⟨i.1, hi⟩).f) := by
  unfold IsActiveState; rfl

/-- Characterization of `IsActiveState`. -/
@[simp, grind =] lemma isActiveState_iff {n : ℕ} {D : ZigZagDiagram.{u, v} n}
    {i : Fin (n + 1)} {s : (D.M i).S} :
    IsActiveState D i s ↔ ∀ hi : i.1 < n, s ∉ Set.range (D.left ⟨i.1, hi⟩).f := by
  unfold IsActiveState; rfl

/-- Componentwise monotonicity: at every stage $i$ and every active state $s \in S_i$, every
locally optimal action for $v_\star^{\mathcal{M}_i}$ remains optimal for
$v_\star^{\mathcal{C}_n} \circ f_i$. -/
def IsComponentMonotonic {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i : Fin (n + 1), Fintype (D.M i).S] [∀ i : Fin (n + 1), MeasurableSingletonClass (D.M i).S]
    [∀ i : Fin (n + 1), Fintype (D.M i).A] (hψ : ∀ i : Fin (n + 1), Function.Surjective (D.M i).ψ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Prop :=
  ∀ (i : Fin (n + 1)) (s : (D.M i).S), IsActiveState D i s →
    ∀ a : ActionAt (D.M i) s,
      IsMaximizingAction (D.M i) γ (optValue (D.M i) (hψ i) hγ₀ hγ₁) s a →
      IsMaximizingAction (D.M i) γ
        (@optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
          (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁ ∘
          (compInclusion D i).f) s a

/-- Definitional unfolding of `IsComponentMonotonic`. -/
lemma isComponentMonotonic_def {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i : Fin (n + 1), Fintype (D.M i).S] [∀ i : Fin (n + 1), MeasurableSingletonClass (D.M i).S]
    [∀ i : Fin (n + 1), Fintype (D.M i).A] (hψ : ∀ i : Fin (n + 1), Function.Surjective (D.M i).ψ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsComponentMonotonic D hψ hγ₀ hγ₁ =
      (∀ (i : Fin (n + 1)) (s : (D.M i).S), IsActiveState D i s →
        ∀ a : ActionAt (D.M i) s,
          IsMaximizingAction (D.M i) γ (optValue (D.M i) (hψ i) hγ₀ hγ₁) s a →
          IsMaximizingAction (D.M i) γ
            (@optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
              (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁ ∘
              (compInclusion D i).f) s a) := by unfold IsComponentMonotonic; rfl

/-- Characterization of `IsComponentMonotonic`. -/
@[simp] lemma isComponentMonotonic_iff {n : ℕ} {D : ZigZagDiagram.{u, v} n}
    [∀ i : Fin (n + 1), Fintype (D.M i).S] [∀ i : Fin (n + 1), MeasurableSingletonClass (D.M i).S]
    [∀ i : Fin (n + 1), Fintype (D.M i).A]
    {hψ : ∀ i : Fin (n + 1), Function.Surjective (D.M i).ψ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} :
    IsComponentMonotonic D hψ hγ₀ hγ₁ ↔
      (∀ (i : Fin (n + 1)) (s : (D.M i).S), IsActiveState D i s →
        ∀ a : ActionAt (D.M i) s,
          IsMaximizingAction (D.M i) γ (optValue (D.M i) (hψ i) hγ₀ hγ₁) s a →
          IsMaximizingAction (D.M i) γ
            (@optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
              (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁ ∘
              (compInclusion D i).f) s a) := by unfold IsComponentMonotonic; rfl

/-- Composite policy on $\mathcal{C}_n$ obtained by following the component policy $\pi_i$ at
the maximal active stage $i = \mathrm{maxStage}(s)$ containing $s$. -/
noncomputable def composedPolicy {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (π : ∀ i : Fin (n + 1), Policy (D.M i)) : Policy (composite D) where
  act s :=
    let i := maxStage D s
    (compInclusion D i).g ((π i).act (maxStage_mem_range D s).choose)
  ψ_eq s := by
    dsimp only; rw [MDP.compat_ψ_apply, Policy.ψ_act]; exact (maxStage_mem_range D s).choose_spec

/-- Evaluation of `composedPolicy D π` at a state $s$ with chosen preimage $s_i$ at
`i = maxStage D s`. -/
lemma composedPolicy_act_eq {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (π : ∀ i : Fin (n + 1), Policy (D.M i)) (s : (composite D).S)
    {sᵢ : (D.M (maxStage D s)).S} (hsᵢ : (compInclusion D (maxStage D s)).f sᵢ = s) :
    (composedPolicy D π).act s =
      (compInclusion D (maxStage D s)).g ((π (maxStage D s)).act sᵢ) := by
  have hchoose : (maxStage_mem_range D s).choose = sᵢ :=
    compInclusion_inj_at_maxStage D (maxStage_mem_range D s).choose_spec hsᵢ
  change (compInclusion D (maxStage D s)).g
      ((π (maxStage D s)).act (maxStage_mem_range D s).choose) =
    (compInclusion D (maxStage D s)).g ((π (maxStage D s)).act sᵢ)
  rw [hchoose]

/-- If a zig-zag diagram `D` is forward-moving and satisfies `IsComponentMonotonic`, then
stitching optimal component policies $\pi_i$ via `composedPolicy D π` yields an optimal policy on
the composite MDP $\mathcal{C}_n$. -/
theorem theorem_zigZag_optimal {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    [∀ i : Fin (n + 1), Fintype (D.M i).S] [∀ i : Fin (n + 1), MeasurableSingletonClass (D.M i).S]
    [∀ i : Fin (n + 1), Fintype (D.M i).A] (hψ : ∀ i : Fin (n + 1), Function.Surjective (D.M i).ψ)
    (hfw : IsForwardMoving D) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hmono : IsComponentMonotonic D hψ hγ₀ hγ₁) {π : ∀ i : Fin (n + 1), Policy (D.M i)}
    (hπ : ∀ i : Fin (n + 1),
      policyValue (D.M i) hγ₀ hγ₁ (π i) = optValue (D.M i) (hψ i) hγ₀ hγ₁) :
    @policyValue (composite D) (fintype_composite_S D)
        (measurableSingletonClass_composite D) γ hγ₀ hγ₁ (composedPolicy D π) =
      @optValue (composite D) (fintype_composite_S D) (fintype_composite_A D)
        (surjective_ψ_composite D hψ) (measurableSingletonClass_composite D) γ hγ₀ hγ₁ := by
  let _ := fintype_composite_S D
  let _ := measurableSingletonClass_composite D
  let _ := fintype_composite_A D
  apply policyValue_eq_optValue_of_isGreedyPolicy (composite D)
    (surjective_ψ_composite D hψ) hγ₀ hγ₁
  rw [isGreedyPolicy_iff_isMaximizingAction]; intro s; rw [isMaximizingAction_iff]; intro b
  let i := maxStage D s
  obtain ⟨sᵢ, hsᵢ⟩ := maxStage_mem_range D s
  have hact : IsActiveState D i sᵢ := fun hi ↦ active_at_maxStage D s hi hsᵢ
  have hgreedy_i :=
    (isGreedyPolicy_optValue_iff_policyValue_eq_optValue (D.M i) (hψ i) hγ₀ hγ₁ (π i)).mpr (hπ i)
  have hmax_comp :=
    hmono i sᵢ hact ((π i).actionAt sᵢ) (isGreedyPolicy_iff_isMaximizingAction.mp hgreedy_i sᵢ)
  obtain ⟨bᵢ, hbᵢ⟩ := exists_compInclusion_g_eq_of_maxStage D hfw s b.1 b.2
  have hψbᵢ : (D.M i).ψ bᵢ = sᵢ :=
    compInclusion_inj_at_maxStage D (by rw [← MDP.compat_ψ_apply, hbᵢ, b.2]) hsᵢ
  have hle := isMaximizingAction_iff.mp hmax_comp ⟨bᵢ, hψbᵢ⟩
  rw [Policy.actionAt_coe] at hle ⊢
  rw [← bellmanActionVal_map (compInclusion D i), ← bellmanActionVal_map (compInclusion D i),
    hbᵢ, ← composedPolicy_act_eq D π s hsᵢ] at hle
  exact hle

end CompositionalOptimality

end Papers.arxiv_2408_13376
