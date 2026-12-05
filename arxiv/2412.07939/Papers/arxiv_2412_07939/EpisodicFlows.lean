module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sotirios Henning, "A Monadic Calculus with
   Episodic Flows", arXiv:2412.07939, https://arxiv.org/abs/2412.07939. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07939.Defs

/-!
# Episodic Flow Categories, Inspection Walk Analysis, and Episodic Inverse Duality

Formalization of Propositions 1.1, 2.1, 2.2, Corollary 2.2.1, and the episodic flow category
$\Phi$ from Sotirios Henning, *A Monadic Calculus with Episodic Flows*
(`arXiv:2412.07939`, `main.tex:163-287`).

## Main results

- `inspectWalk_dichotomy`, `inspectWalk_last_omegaStar`, and `inspectWalk_transpose_inv`:
  termination, boundary, and transpose-involution properties of the inspection walk.
- `prop_1_1_finite_counterexample`, `epFlowCat_of_closed_grid_subcategory`, and
  `phiEpisodicFlowCategory`: counterexample showing why episode closure is necessary in
  Proposition 1.1 (`prop:EpFlowCat`, `main.tex:163-186`), the general construction under
  episode closure, and the concrete episodic flow category $\Phi$ (`main.tex:195-199`).
- `prop_2_1_inspection_flow_eq_succeed_omega_iff` and `remark_inspection_eq_succeed_omega_iff`:
  Proposition 2.1 (`main.tex:243-251`) and its characterization remark (`main.tex:257-259`).
- `prop_2_2_counterexample`, `cor_2_2_1_counterexample`, `prop_2_2_repaired`, and
  `cor_2_2_1_repaired`: compiling counterexamples on non-empty lattices containing an empty
  subflow and the sharp repaired versions of Proposition 2.2 (`main.tex:273-283`) and
  Corollary 2.2.1 (`main.tex:285-287`) for hereditarily non-empty process lattices.
-/

public section

namespace Papers.arxiv_2412_07939

open CategoryTheory

/-! ### Grid Inspection Walk Properties -/

/-- Starting inside an $m \times n$ grid (`r < m`, `c < n`), `inspectWalk` terminates either at
the bottom border `(m, c')` with `c' < n` or at the right border `(r', n)` with `r' < m`. -/
theorem inspectWalk_dichotomy {m n : ℕ} (entryDec : Fin m → Fin n → Episodic) :
    ∀ (r c : ℕ), r < m → c < n →
      ((inspectWalk entryDec r c).1 = m ∧ (inspectWalk entryDec r c).2 < n) ∨
      ((inspectWalk entryDec r c).1 < m ∧ (inspectWalk entryDec r c).2 = n) := by
  intro r c hr hc
  generalize hk : (m - r) + (n - c) = k
  induction k using Nat.strong_induction_on generalizing r c with
  | _ k ih =>
    cases hval : entryDec ⟨r, hr⟩ ⟨c, hc⟩ with
    | omega =>
      rw [inspectWalk_step_omega entryDec hr hc hval]
      by_cases hr' : r + 1 < m
      · exact ih ((m - (r + 1)) + (n - c)) (by omega) (r + 1) c hr' hc rfl
      · have hrm : m ≤ r + 1 := Nat.not_lt.mp hr'
        rw [inspectWalk_of_ge_rows entryDec hrm]
        exact Or.inl ⟨by omega, hc⟩
    | omegaStar =>
      rw [inspectWalk_step_omegaStar entryDec hr hc hval]
      by_cases hc' : c + 1 < n
      · exact ih ((m - r) + (n - (c + 1))) (by omega) r (c + 1) hr hc' rfl
      · have hcn : n ≤ c + 1 := Nat.not_lt.mp hc'
        rw [inspectWalk_of_ge_cols entryDec hcn]
        exact Or.inr ⟨hr, by omega⟩

/-- If `inspectWalk` starts inside an $m \times n$ grid and exits on the right (`col = n`),
then the last visited cell `(r', n - 1)` necessarily reduced to `ω*`. -/
theorem inspectWalk_last_omegaStar {m n : ℕ} (entryDec : Fin m → Fin n → Episodic)
    (r c : ℕ) (hr : r < m) (hc : c < n)
    (hrow : (inspectWalk entryDec r c).1 < m)
    (hcol : (inspectWalk entryDec r c).2 = n) :
    entryDec ⟨(inspectWalk entryDec r c).1, hrow⟩
      ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le c) hc) Nat.one_pos⟩ = .omegaStar := by
  generalize hk : (m - r) + (n - c) = k
  induction k using Nat.strong_induction_on generalizing r c with
  | _ k ih =>
    cases hval : entryDec ⟨r, hr⟩ ⟨c, hc⟩ with
    | omega =>
      have hstep := inspectWalk_step_omega entryDec hr hc hval
      by_cases hr' : r + 1 < m
      · have hrow' : (inspectWalk entryDec (r + 1) c).1 < m := by rwa [← hstep]
        have hcol' : (inspectWalk entryDec (r + 1) c).2 = n := by rwa [← hstep]
        have hih := ih ((m - (r + 1)) + (n - c)) (by omega) (r + 1) c hr' hc hrow' hcol' rfl
        simpa [hstep] using hih
      · have hrm : m ≤ r + 1 := Nat.not_lt.mp hr'
        rw [hstep, inspectWalk_of_ge_rows entryDec hrm] at hrow
        omega
    | omegaStar =>
      have hstep := inspectWalk_step_omegaStar entryDec hr hc hval
      by_cases hc' : c + 1 < n
      · have hrow' : (inspectWalk entryDec r (c + 1)).1 < m := by rwa [← hstep]
        have hcol' : (inspectWalk entryDec r (c + 1)).2 = n := by rwa [← hstep]
        have hih := ih ((m - r) + (n - (c + 1))) (by omega) r (c + 1) hr hc' hrow' hcol' rfl
        simpa [hstep] using hih
      · have hcn : n ≤ c + 1 := Nat.not_lt.mp hc'
        have hend : inspectWalk entryDec r c = (r, c + 1) := by
          rw [hstep, inspectWalk_of_ge_cols entryDec hcn]
        have hfin_r : (⟨(inspectWalk entryDec r c).1, hrow⟩ : Fin m) = ⟨r, hr⟩ := by
          apply Fin.ext
          simp [hend]
        have hfin_c :
            (⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le c) hc) Nat.one_pos⟩ : Fin n) =
              ⟨c, hc⟩ := by
          apply Fin.ext
          change n - 1 = c
          omega
        rw [hfin_r, hfin_c]
        exact hval

/-- Transpose-involution duality of `inspectWalk`: transposing the decision table and applying
`Episodic.inv` swaps the terminal coordinates `(r', c')` to `(c', r')`. -/
theorem inspectWalk_transpose_inv {m n : ℕ} (entryDec : Fin m → Fin n → Episodic) :
    ∀ (r c : ℕ),
      inspectWalk (fun (j : Fin n) (i : Fin m) => (entryDec i j).inv) c r =
        (inspectWalk entryDec r c).swap := by
  intro r c
  generalize hk : (m - r) + (n - c) = k
  induction k using Nat.strong_induction_on generalizing r c with
  | _ k ih =>
    by_cases hr : r < m
    · by_cases hc : c < n
      · cases hval : entryDec ⟨r, hr⟩ ⟨c, hc⟩ with
        | omega =>
          have hinv : (entryDec ⟨r, hr⟩ ⟨c, hc⟩).inv = .omegaStar := by simp [hval]
          rw [inspectWalk_step_omega entryDec hr hc hval,
            inspectWalk_step_omegaStar (fun j i => (entryDec i j).inv) hc hr hinv]
          exact ih ((m - (r + 1)) + (n - c)) (by omega) (r + 1) c rfl
        | omegaStar =>
          have hinv : (entryDec ⟨r, hr⟩ ⟨c, hc⟩).inv = .omega := by simp [hval]
          rw [inspectWalk_step_omegaStar entryDec hr hc hval,
            inspectWalk_step_omega (fun j i => (entryDec i j).inv) hc hr hinv]
          exact ih ((m - r) + (n - (c + 1))) (by omega) r (c + 1) rfl
      · have hcn : n ≤ c := Nat.not_lt.mp hc
        rw [inspectWalk_of_ge_cols entryDec hcn,
          inspectWalk_of_ge_rows (fun j i => (entryDec i j).inv) hcn]
        rfl
    · have hrm : m ≤ r := Nat.not_lt.mp hr
      rw [inspectWalk_of_ge_rows entryDec hrm,
        inspectWalk_of_ge_cols (fun j i => (entryDec i j).inv) hrm]
      rfl

/-- Walking along a $1 \times n$ row from column `c ≤ n` reaches `(0, n)` when all entries at
indices `j ≥ c` reduce to `ω*`. -/
theorem inspectWalk_row_all_omegaStar {n : ℕ} (entryDec : Fin 1 → Fin n → Episodic) :
    ∀ (c : ℕ), c ≤ n →
      (∀ (j : Fin n), c ≤ j.val → entryDec ⟨0, Nat.one_pos⟩ j = .omegaStar) →
      inspectWalk entryDec 0 c = (0, n) := by
  intro c hc
  generalize hd : n - c = d
  induction d generalizing c with
  | zero =>
    intro _
    have hcn : c = n := by omega
    subst hcn
    exact inspectWalk_of_ge_cols entryDec (le_refl _)
  | succ d ih =>
    intro hall
    have hlt : c < n := by omega
    have hcur : entryDec ⟨0, Nat.one_pos⟩ ⟨c, hlt⟩ = .omegaStar := hall ⟨c, hlt⟩ (le_refl c)
    rw [inspectWalk_step_omegaStar entryDec Nat.one_pos hlt hcur]
    exact ih (c + 1) (by omega) (by omega) (fun j hj => hall j (by omega))

/-- Walking along a $1 \times n$ row stops at `(1, k)` when entry `k` is the first `ω`. -/
theorem inspectWalk_row_first_omega {n : ℕ} (entryDec : Fin 1 → Fin n → Episodic)
    {k : ℕ} (hk : k < n)
    (hpre : ∀ (j : Fin n), j.val < k → entryDec ⟨0, Nat.one_pos⟩ j = .omegaStar)
    (hat : entryDec ⟨0, Nat.one_pos⟩ ⟨k, hk⟩ = .omega) :
    inspectWalk entryDec 0 0 = (1, k) := by
  suffices h : ∀ (c : ℕ), c ≤ k → inspectWalk entryDec 0 c = (1, k) from h 0 (Nat.zero_le k)
  intro c hc
  generalize hd : k - c = d
  induction d generalizing c with
  | zero =>
    have hck : c = k := by omega
    subst hck
    rw [inspectWalk_step_omega entryDec Nat.one_pos hk hat,
      inspectWalk_of_ge_rows entryDec (le_refl 1)]
  | succ d ih =>
    have hclt : c < n := by omega
    have hcur : entryDec ⟨0, Nat.one_pos⟩ ⟨c, hclt⟩ = .omegaStar := by
      apply hpre ⟨c, hclt⟩
      change c < k
      omega
    rw [inspectWalk_step_omegaStar entryDec Nat.one_pos hclt hcur]
    exact ih (c + 1) (by omega) (by omega)

/-- Walking down an $m \times 1$ column stops at `(k, 1)` when entry `k` is the first `ω*`. -/
theorem inspectWalk_col_first_omegaStar {m : ℕ} (entryDec : Fin m → Fin 1 → Episodic)
    {k : ℕ} (hk : k < m)
    (hpre : ∀ (i : Fin m), i.val < k → entryDec i ⟨0, Nat.one_pos⟩ = .omega)
    (hat : entryDec ⟨k, hk⟩ ⟨0, Nat.one_pos⟩ = .omegaStar) :
    inspectWalk entryDec 0 0 = (k, 1) := by
  suffices h : ∀ (r : ℕ), r ≤ k → inspectWalk entryDec r 0 = (k, 1) from h 0 (Nat.zero_le k)
  intro r hr
  generalize hd : k - r = d
  induction d generalizing r with
  | zero =>
    have hrk : r = k := by omega
    subst hrk
    rw [inspectWalk_step_omegaStar entryDec hk Nat.one_pos hat,
      inspectWalk_of_ge_cols entryDec (le_refl 1)]
  | succ d ih =>
    have hrlt : r < m := by omega
    have hcur : entryDec ⟨r, hrlt⟩ ⟨0, Nat.one_pos⟩ = .omega := by
      apply hpre ⟨r, hrlt⟩
      change r < k
      omega
    rw [inspectWalk_step_omega entryDec hrlt Nat.one_pos hcur]
    exact ih (r + 1) (by omega) (by omega)

/-- Inspecting a $1 \times 1$ singleton lattice `(α)` returns `(ω*, α)` if `δ⟨α⟩ = ω*` and
`ω` if `δ⟨α⟩ = ω`. -/
theorem inspect_singletonLattice (α : Action) :
    (singletonLattice α).inspect =
      if reduction α.inspect = .omegaStar then .succeed α else .fail := by
  rw [ProcessLattice.inspect_of_nonempty Nat.one_ne_zero Nat.one_ne_zero]
  have hdec : (singletonLattice α).entryDecisions ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ =
      reduction α.inspect := by
    rw [ProcessLattice.entryDecisions_apply]
  cases h : reduction α.inspect with
  | omega =>
    have hwalk : inspectWalk (singletonLattice α).entryDecisions 0 0 = (1, 0) := by
      rw [inspectWalk_step_omega _ Nat.one_pos Nat.one_pos (hdec.trans h),
        inspectWalk_of_ge_rows _ (le_refl 1)]
    have hfail : (singletonLattice α).failureCount = 1 := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : (singletonLattice α).successCount = 0 := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    simp [hfail, hsucc]
  | omegaStar =>
    have hwalk : inspectWalk (singletonLattice α).entryDecisions 0 0 = (0, 1) := by
      rw [inspectWalk_step_omegaStar _ Nat.one_pos Nat.one_pos (hdec.trans h),
        inspectWalk_of_ge_cols _ (le_refl 1)]
    have hfail : (singletonLattice α).failureCount = 0 := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : (singletonLattice α).successCount = 1 := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    simp [hfail, hsucc]

/-- A $1 \times n$ row process lattice reduces to `ω*` iff every entry reduces to `ω*`. -/
theorem reduction_inspect_row_eq_omegaStar_iff (n : ℕ) (f : Fin n → Action) :
    reduction (ProcessLattice.row n f).inspect = .omegaStar ↔
      ∀ j : Fin n, reduction (f j).inspect = .omegaStar := by
  by_cases hn : n = 0
  · subst hn
    have hemp : (ProcessLattice.row 0 f).IsEmpty :=
      (ProcessLattice.isEmpty_iff _).mpr (Or.inr rfl)
    rw [ProcessLattice.inspect_of_isEmpty hemp]
    simp
  · constructor
    · intro hred j
      by_contra hne
      have hj : reduction (f j).inspect = .omega := by
        cases hfj : reduction (f j).inspect
        · rfl
        · exact absurd hfj hne
      classical
      have hex : ∃ k : ℕ, ∃ hk : k < n, reduction (f ⟨k, hk⟩).inspect = .omega :=
        ⟨j.val, j.isLt, hj⟩
      let k := Nat.find hex
      have hk_spec : ∃ hk : k < n, reduction (f ⟨k, hk⟩).inspect = .omega := Nat.find_spec hex
      rcases hk_spec with ⟨hk, hkat⟩
      have hpre : ∀ j' : Fin n, j'.val < k →
          (ProcessLattice.row n f).entryDecisions ⟨0, Nat.one_pos⟩ j' = .omegaStar := by
        intro j' hj'
        rw [ProcessLattice.entryDecisions_apply]
        cases hfj' : reduction (f j').inspect with
        | omega =>
          have hmin := Nat.find_min hex hj'
          exact absurd ⟨j'.isLt, hfj'⟩ hmin
        | omegaStar => rfl
      have hat : (ProcessLattice.row n f).entryDecisions ⟨0, Nat.one_pos⟩ ⟨k, hk⟩ = .omega := by
        rw [ProcessLattice.entryDecisions_apply]
        exact hkat
      have hwalk := inspectWalk_row_first_omega (ProcessLattice.row n f).entryDecisions hk hpre hat
      have hfail : (ProcessLattice.row n f).failureCount = 1 := by
        rw [ProcessLattice.failureCount_eq_fst, hwalk]
      rw [ProcessLattice.inspect_of_nonempty Nat.one_ne_zero hn] at hred
      simp [hfail] at hred
    · intro hall
      have hdec : ∀ j : Fin n, 0 ≤ j.val →
          (ProcessLattice.row n f).entryDecisions ⟨0, Nat.one_pos⟩ j = .omegaStar := by
        intro j _
        rw [ProcessLattice.entryDecisions_apply]
        exact hall j
      have hwalk :=
        inspectWalk_row_all_omegaStar (ProcessLattice.row n f).entryDecisions 0 (Nat.zero_le n) hdec
      have hfail : (ProcessLattice.row n f).failureCount = 0 := by
        rw [ProcessLattice.failureCount_eq_fst, hwalk]
      have hsucc : (ProcessLattice.row n f).successCount = n := by
        rw [ProcessLattice.successCount_eq_snd, hwalk]
      rw [ProcessLattice.inspect_of_nonempty Nat.one_ne_zero hn]
      simp [hfail, hsucc]

/-! ### Proposition 1.1 (`prop:EpFlowCat`) and the Episodic Flow Category $\Phi$ -/

/-- The identity reducible structure on **Ep** itself. -/
def epReducibleSelf : ReducibleCategory Episodic where
  incl := 𝟭 Episodic
  fullyFaithful := Functor.FullyFaithful.id Episodic
  obj_injective _ _ h := h

/-- Counterexample showing that a finite reducible subcategory of **Cat** (specifically **Ep**
itself, which vacuously satisfies the flow-shape hypothesis of Proposition 1.1 with zero flows)
cannot be episodic, because $|E(\mathbf{Ep})| = 3 > 2 = |\mathrm{ob}(\mathbf{Ep})|$
(see Formalization Notes on Proposition 1.1, `prop:EpFlowCat`, `main.tex:163-165`). -/
theorem prop_1_1_finite_counterexample :
    IsEmpty (EpisodicStructure epReducibleSelf) := by
  refine ⟨fun ep => ?_⟩
  have hle : Fintype.card (Episode Episodic) ≤ Fintype.card Episodic :=
    Fintype.card_le_of_injective ep.embed ep.embed.injective
  have hcard_ep : Fintype.card (Episode Episodic) = 3 := by
    rw [Fintype.card_congr (Episode.equivOption Episodic), Fintype.card_option, Episodic.card]
  rw [hcard_ep, Episodic.card] at hle
  omega

/-- Unique functor from any small category `C` into the terminal category `EpTerminalCat e`. -/
def functorToEpTerminalCat {C : Type} [Category.{0} C] (e : Episodic) :
    C ⥤ EpTerminalCat e where
  obj _ := ⟨⟨e, rfl⟩⟩
  map _ := eqToHom rfl

/-- Any two functors into `EpTerminalCat e` are equal. -/
theorem functorToEpTerminalCat_unique {C : Type} [Category.{0} C] (e : Episodic)
    (F : C ⥤ EpTerminalCat e) : F = functorToEpTerminalCat e := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun {X Y} f => Subsingleton.elim _ _)
  cases h : F.obj X with
  | mk val =>
    cases val with
    | mk x hx =>
      subst hx
      rfl

private theorem catHom_eq_of_codomain_epTerminal {A B : Cat.{0, 0}} {e : Episodic}
    (hB : B = Cat.of (EpTerminalCat e)) (u v : A ⟶ B) : u = v := by
  subst hB
  apply Cat.Hom.ext
  rw [functorToEpTerminalCat_unique e u.toFunctor,
    functorToEpTerminalCat_unique e v.toFunctor]

/-- General repaired Proposition 1.1 (`prop:EpFlowCat`, `main.tex:163-186`):
any full subcategory `C` of **Cat** containing the terminal episodic categories
`EpTerminalCat ω`, `EpTerminalCat ω*` as a full subcategory, whose flows are $m \times n$ grids
of objects in `C`, and which is closed under the episode embedding `E(C) ↪ C` and equipped with
an inspection map `C → E(C)`, is an episodic flow category. -/
def epFlowCat_of_closed_grid_subcategory
    (C : Type) [Category.{0} C]
    (toCat : C ⥤ Cat.{0, 0}) (hff : toCat.FullyFaithful)
    (epObj : Episodic → C) (hep_inj : Function.Injective epObj)
    (hep_cat : ∀ e : Episodic, toCat.obj (epObj e) = Cat.of (EpTerminalCat e))
    (flowDims : C → ℕ × ℕ)
    (flowEntry : (φ : C) → Fin (flowDims φ).1 → Fin (flowDims φ).2 → C)
    (epEmbed : Episode C ↪ C) (hepEmbed_fail : epEmbed .fail = epObj .omega)
    (inspectFn : C → Episode C) :
    EpisodicFlowCategory C := by
  let inclFun : Episodic ⥤ C := {
    obj := epObj
    map := fun {x y} _ =>
      hff.preimage
        (eqToHom (hep_cat x) ≫
          CategoryTheory.Functor.toCatHom (functorToEpTerminalCat (C := EpTerminalCat x) y) ≫
          eqToHom (hep_cat y).symm)
    map_id := fun x => by
      apply hff.map_injective
      exact catHom_eq_of_codomain_epTerminal (hep_cat x) _ _
    map_comp := fun {x y z} _ _ => by
      apply hff.map_injective
      exact catHom_eq_of_codomain_epTerminal (hep_cat z) _ _
  }
  let inclFF : inclFun.FullyFaithful := {
    preimage := fun {x y} _ => (instUniqueEpHom x y).default
    map_preimage := fun {x y} _ => by
      apply hff.map_injective
      exact catHom_eq_of_codomain_epTerminal (hep_cat y) _ _
    preimage_map := fun {x y} f => ((instUniqueEpHom x y).uniq f).symm
  }
  let redCat : ReducibleCategory C := {
    incl := inclFun
    fullyFaithful := inclFF
    obj_injective := hep_inj
  }
  let collectOp : ℕ → ℕ → C → Episode C := fun p q φ =>
    if hp : p < (flowDims φ).1 then
      if hq : q < (flowDims φ).2 then
        .succeed (flowEntry φ ⟨p, hp⟩ ⟨q, hq⟩)
      else .fail
    else .fail
  exact {
    toReducibleCategory := redCat
    inspectible := (isInspectible_iff redCat).mpr (fun α => by
      constructor
      · refine ⟨hff.preimage (CategoryTheory.Functor.toCatHom (functorToEpTerminalCat .omegaStar) ≫
          eqToHom (hep_cat .omegaStar).symm)⟩
      · refine ⟨hff.preimage (CategoryTheory.Functor.toCatHom (functorToEpTerminalCat .omega) ≫
          eqToHom (hep_cat .omega).symm)⟩)
    collectible := {
      mem := fun α φ => ∃ p q, collectOp p q φ = .succeed α
      collect := collectOp
      mem_iff_exists_collect := fun _ _ => Iff.rfl
    }
    episodic := {
      embed := epEmbed
      embed_fail := hepEmbed_fail
    }
    inspect := inspectFn
  }

/-- Canonical injective episode embedding $E(\Phi) \hookrightarrow \mathrm{ob}(\Phi)$
sending $\omega \mapsto \omega$ and $(\omega^*, \alpha) \mapsto (\omega^*\;\alpha)$
(Definitions 1.7 and 2.10, `main.tex:137-139, 302-306`). -/
def phiEpisodeEmbed : Episode Action ↪ Action where
  toFun
    | .fail => .episodic .omega
    | .succeed α => (pairLattice α).toAction
  inj' := by
    intro e₁ e₂ h
    cases e₁ with
    | fail =>
      cases e₂ with
      | fail => rfl
      | succeed β => exact Action.noConfusion h
    | succeed α =>
      cases e₂ with
      | fail => exact Action.noConfusion h
      | succeed β =>
        have hΛ : pairLattice α = pairLattice β := ProcessLattice.toAction_injective h
        have h1 : unwrapPairLattice (pairLattice α) = unwrapPairLattice (pairLattice β) :=
          congrArg unwrapPairLattice hΛ
        rw [unwrapPairLattice_pairLattice, unwrapPairLattice_pairLattice] at h1
        exact congrArg Episode.succeed (Option.some.inj h1)

/-- The concrete episodic flow category $\Phi$ (Definition 2.1, `main.tex:195-199`),
constructed as a full subcategory of **Cat** equipped with recursive inspection `Action.inspect`. -/
def phiEpisodicFlowCategory : EpisodicFlowCategory Action :=
  epFlowCat_of_closed_grid_subcategory
    Action actionToCatFunctor actionToCatFunctor_fullyFaithful
    Action.episodic (fun _ _ h => Action.episodic.inj h) (fun _ => rfl)
    (fun a => match a with | .episodic _ => (0, 0) | .flow m n _ => (m, n))
    (fun a => match a with
      | .episodic _ => fun i => Fin.elim0 i
      | .flow _ _ E => E)
    phiEpisodeEmbed rfl Action.inspect

/-- Embedded `ω` object of $\Phi$. -/
theorem phiEpisodicFlowCategory_omega :
    phiEpisodicFlowCategory.omega = .episodic .omega := by rfl

/-- Embedded `ω*` object of $\Phi$. -/
theorem phiEpisodicFlowCategory_omegaStar :
    phiEpisodicFlowCategory.omegaStar = .episodic .omegaStar := by rfl

/-- Inspection operation of $\Phi$ coincides with `Action.inspect`. -/
theorem phiEpisodicFlowCategory_inspect (α : Action) :
    phiEpisodicFlowCategory.inspect α = α.inspect := by rfl

/-- Unconditional non-vacuity witness for $\Phi$: there exists a non-empty episodic flow in $\Phi$
which forms the vertex of a cone over **Ep** and succeeds upon inspection. -/
theorem phi_exists_episodicFlow_witness :
    ∃ α : Action,
      IsEpisodicFlow phiEpisodicFlowCategory α ∧
      (∃ c : Limits.Cone phiEpisodicFlowCategory.incl, c.pt = α) ∧
      phiEpisodicFlowCategory.reducedInspect α = .omegaStar := by
  let α := (singletonLattice (.episodic .omegaStar)).toAction
  have hflow_act : IsFlow phiEpisodicFlowCategory.toActionCategory α := by
    rw [isFlow_iff, phiEpisodicFlowCategory_omega, phiEpisodicFlowCategory_omegaStar]
    constructor
    · intro h; exact Action.noConfusion h
    · intro h; exact Action.noConfusion h
  have hflow : IsEpisodicFlow phiEpisodicFlowCategory α :=
    (isEpisodicFlow_iff _ _).mpr hflow_act
  refine ⟨α, hflow, hflow_act.exists_cone, ?_⟩
  rw [EpisodicFlowCategory.reducedInspect_eq, phiEpisodicFlowCategory_inspect]
  change reduction (singletonLattice (.episodic .omegaStar)).toAction.inspect = .omegaStar
  rw [ProcessLattice.inspect_toAction, inspect_singletonLattice]
  simp

/-! ### Proposition 2.1 (`main.tex:243-251`) and Remark (`main.tex:257-259`) -/

/-- **Proposition 2.1** (`main.tex:243-251`):
For a flow (modeled by a process lattice $\Lambda$), $\langle \Lambda \rangle = (\omega^*, \omega)$
if and only if there are no elements in $\Lambda$ (i.e. $\Lambda$ is empty). -/
theorem prop_2_1_inspection_flow_eq_succeed_omega_iff (Λ : ProcessLattice) :
    Λ.inspect = .succeed (.episodic .omega) ↔ Λ.IsEmpty := by
  constructor
  · intro hinspect
    by_contra hne
    rw [ProcessLattice.isEmpty_iff] at hne
    push Not at hne
    rcases hne with ⟨hm, hn⟩
    rw [ProcessLattice.inspect_of_nonempty hm hn] at hinspect
    split_ifs at hinspect with hterm
    · have hentry : Λ.entries ⟨Λ.failureCount, hterm.2⟩
          ⟨Λ.cols - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩ = .episodic .omega :=
        Episode.succeed.inj hinspect
      have hlast := inspectWalk_last_omegaStar Λ.entryDecisions 0 0
        (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
        (by rw [← ProcessLattice.failureCount_eq_fst]; exact hterm.2)
        (by rw [← ProcessLattice.successCount_eq_snd]; exact hterm.1)
      have hfin : (⟨(inspectWalk Λ.entryDecisions 0 0).1,
          by rw [← ProcessLattice.failureCount_eq_fst]; exact hterm.2⟩ : Fin Λ.rows) =
          ⟨Λ.failureCount, hterm.2⟩ := by
        apply Fin.ext
        exact (ProcessLattice.failureCount_eq_fst Λ).symm
      rw [hfin, ProcessLattice.entryDecisions_apply, hentry] at hlast
      simp at hlast
  · exact ProcessLattice.inspect_of_isEmpty

/-- Remark at `main.tex:257-259`: the only actions $\alpha \in \mathrm{ob}(\Phi)$ satisfying
$\langle \alpha \rangle = (\omega^*, \omega)$ are $\alpha = \omega^*$ and empty flows. -/
theorem remark_inspection_eq_succeed_omega_iff (α : Action) :
    α.inspect = .succeed (.episodic .omega) ↔
      α = .episodic .omegaStar ∨ ∃ Λ : ProcessLattice, α = Λ.toAction ∧ Λ.IsEmpty := by
  cases α with
  | episodic e =>
    cases e with
    | omega =>
      simp only [Action.inspect_omega, reduceCtorEq, false_iff]
      rintro (h | ⟨Λ, h, _⟩) <;> cases h
    | omegaStar =>
      simp
  | flow m n entries =>
    let Λ : ProcessLattice := ⟨m, n, entries⟩
    have hact : Action.flow m n entries = Λ.toAction := rfl
    rw [hact, ProcessLattice.inspect_toAction, prop_2_1_inspection_flow_eq_succeed_omega_iff]
    constructor
    · intro hemp
      exact Or.inr ⟨Λ, rfl, hemp⟩
    · rintro (h | ⟨Λ', hEq, hemp⟩)
      · cases h
      · have := ProcessLattice.toAction_injective hEq
        rwa [this]

/-! ### Proposition 2.2 (`main.tex:273-283`) and Corollary 2.2.1 (`main.tex:285-287`) -/

/-- Compiling counterexample to the literal statement of Proposition 2.2 (`main.tex:273-275`):
the non-empty $1 \times 1$ process lattice $\Lambda = (\emptyset)$ containing the empty $0 \times 0$
flow satisfies $m, n > 0$, yet $(\delta\langle \Lambda \rangle)^* = \omega \neq \omega^* =
\delta\langle \Lambda^* \rangle$. -/
theorem prop_2_2_counterexample :
    ∃ Λ : ProcessLattice,
      0 < Λ.rows ∧ 0 < Λ.cols ∧
      (reduction Λ.inspect).inv ≠ reduction Λ.epInverse.inspect := by
  let Λ := singletonLattice ProcessLattice.empty.toAction
  have hemp : ProcessLattice.empty.toAction.inspect = .succeed (.episodic .omega) := by
    rw [ProcessLattice.inspect_toAction]
    exact ProcessLattice.inspect_of_isEmpty ProcessLattice.empty_isEmpty
  have hinv_empty : ProcessLattice.empty.toAction.epInverse = ProcessLattice.empty.toAction := by
    change (Action.flow 0 0 (fun i => Fin.elim0 i)).epInverse = _
    rw [Action.epInverse_flow]
    congr 1
    funext i
    exact Fin.elim0 i
  have hΛ_inv : Λ.epInverse = Λ := by
    refine ProcessLattice.ext rfl rfl ?_
    intro i j
    exact hinv_empty
  have hinspect : Λ.inspect = .succeed ProcessLattice.empty.toAction := by
    dsimp only [Λ]
    rw [inspect_singletonLattice, hemp]
    simp
  refine ⟨Λ, Nat.one_pos, Nat.one_pos, ?_⟩
  rw [hΛ_inv, hinspect]
  simp

/-- Compiling counterexample to the literal statement of Corollary 2.2.1 (`main.tex:285-287`):
for the non-empty $1 \times 1$ process lattice $\Lambda = (\emptyset)$, $S(\Lambda) = 1 \neq 0 =
F(\Lambda^*)$. -/
theorem cor_2_2_1_counterexample :
    ∃ Λ : ProcessLattice,
      ¬Λ.IsEmpty ∧ Λ.successCount ≠ Λ.epInverse.failureCount := by
  let Λ := singletonLattice ProcessLattice.empty.toAction
  have hemp : ProcessLattice.empty.toAction.inspect = .succeed (.episodic .omega) := by
    rw [ProcessLattice.inspect_toAction]
    exact ProcessLattice.inspect_of_isEmpty ProcessLattice.empty_isEmpty
  have hinv_empty : ProcessLattice.empty.toAction.epInverse = ProcessLattice.empty.toAction := by
    change (Action.flow 0 0 (fun i => Fin.elim0 i)).epInverse = _
    rw [Action.epInverse_flow]
    congr 1
    funext i
    exact Fin.elim0 i
  have hΛ_inv : Λ.epInverse = Λ := by
    refine ProcessLattice.ext rfl rfl ?_
    intro i j
    exact hinv_empty
  have hwalk : inspectWalk Λ.entryDecisions 0 0 = (0, 1) := by
    have h00 : Λ.entryDecisions ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ = .omegaStar := by
      rw [ProcessLattice.entryDecisions_apply]
      change reduction ProcessLattice.empty.toAction.inspect = .omegaStar
      rw [hemp]
      exact reduction_succeed _
    rw [inspectWalk_step_omegaStar _ Nat.one_pos Nat.one_pos h00,
      inspectWalk_of_ge_cols _ (le_refl 1)]
  refine ⟨Λ, ?_, ?_⟩
  · rw [ProcessLattice.isEmpty_iff]
    simp [Λ]
  · rw [hΛ_inv, ProcessLattice.successCount_eq_snd, ProcessLattice.failureCount_eq_fst, hwalk]
    decide

/-- Entry-duality hypothesis: every cell of $\Lambda$ satisfies the episodic-inverse duality
$\delta\langle (\Lambda_{ij})^* \rangle = (\delta\langle \Lambda_{ij} \rangle)^*$. -/
def ProcessLattice.HasEntryDuality (Λ : ProcessLattice) : Prop :=
  ∀ (i : Fin Λ.rows) (j : Fin Λ.cols),
    reduction (Λ.entries i j).epInverse.inspect = (reduction (Λ.entries i j).inspect).inv

/-- Under entry duality, inspecting $\Lambda^*$ swaps the terminal walk coordinates of $\Lambda$. -/
theorem inspectEnd_epInverse_of_entryDuality {Λ : ProcessLattice}
    (h : Λ.HasEntryDuality) :
    Λ.epInverse.inspectEnd = Λ.inspectEnd.swap := by
  rw [ProcessLattice.inspectEnd_eq_walk, ProcessLattice.inspectEnd_eq_walk]
  have hdec : Λ.epInverse.entryDecisions = fun j i => (Λ.entryDecisions i j).inv := by
    funext j i
    rw [ProcessLattice.entryDecisions_apply, ProcessLattice.entryDecisions_apply]
    exact h i j
  rw [hdec]
  exact inspectWalk_transpose_inv Λ.entryDecisions 0 0

/-- Sharp entry-duality form of Corollary 2.2.1: $S(\Lambda) = F(\Lambda^*)$ and
$F(\Lambda) = S(\Lambda^*)$. -/
theorem counts_epInverse_of_entryDuality {Λ : ProcessLattice} (h : Λ.HasEntryDuality) :
    Λ.successCount = Λ.epInverse.failureCount ∧
    Λ.failureCount = Λ.epInverse.successCount := by
  have hswap := inspectEnd_epInverse_of_entryDuality h
  constructor
  · rw [ProcessLattice.successCount_eq_inspectEnd_snd,
      ProcessLattice.failureCount_eq_inspectEnd_fst, hswap]
    rfl
  · rw [ProcessLattice.failureCount_eq_inspectEnd_fst,
      ProcessLattice.successCount_eq_inspectEnd_snd, hswap]
    rfl

/-- Sharp entry-duality form of Proposition 2.2: for any $m \times n$ process lattice with
$m, n > 0$ whose entries satisfy duality, $(\delta\langle \Lambda \rangle)^* =
\delta\langle \Lambda^* \rangle$. -/
theorem reduction_inspect_epInverse_of_entryDuality {Λ : ProcessLattice}
    (hm : 0 < Λ.rows) (hn : 0 < Λ.cols) (h : Λ.HasEntryDuality) :
    (reduction Λ.inspect).inv = reduction Λ.epInverse.inspect := by
  have hswap := inspectEnd_epInverse_of_entryDuality h
  have hdich := inspectWalk_dichotomy Λ.entryDecisions 0 0 hm hn
  rw [← ProcessLattice.inspectEnd_eq_walk] at hdich
  have hfail : Λ.failureCount = Λ.inspectEnd.1 := ProcessLattice.failureCount_eq_inspectEnd_fst Λ
  have hsucc : Λ.successCount = Λ.inspectEnd.2 := ProcessLattice.successCount_eq_inspectEnd_snd Λ
  have hfail' : Λ.epInverse.failureCount = Λ.inspectEnd.2 := by
    rw [ProcessLattice.failureCount_eq_inspectEnd_fst, hswap]
    rfl
  have hsucc' : Λ.epInverse.successCount = Λ.inspectEnd.1 := by
    rw [ProcessLattice.successCount_eq_inspectEnd_snd, hswap]
    rfl
  have hrows' : Λ.epInverse.rows = Λ.cols := rfl
  have hcols' : Λ.epInverse.cols = Λ.rows := rfl
  rw [ProcessLattice.inspect_of_nonempty (Nat.ne_of_gt hm) (Nat.ne_of_gt hn),
    ProcessLattice.inspect_of_nonempty (Nat.ne_of_gt hn) (Nat.ne_of_gt hm)]
  rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc1 : ¬(Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows) := by omega
    have hc2 : Λ.epInverse.successCount = Λ.epInverse.cols ∧
        Λ.epInverse.failureCount < Λ.epInverse.rows := ⟨by omega, by omega⟩
    simp [hc1, hc2]
  · have hc1 : Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows := ⟨by omega, by omega⟩
    have hc2 : ¬(Λ.epInverse.successCount = Λ.epInverse.cols ∧
        Λ.epInverse.failureCount < Λ.epInverse.rows) := by omega
    simp [hc1, hc2]

/-- An action is **hereditarily non-empty** when neither it nor any nested subflow is an empty
process lattice. -/
inductive Action.HereditarilyNonempty : Action → Prop
  | episodic (e : Episodic) : Action.HereditarilyNonempty (.episodic e)
  | flow {m n : ℕ} {entries : Fin m → Fin n → Action}
      (hm : 0 < m) (hn : 0 < n)
      (hentries : ∀ i j, Action.HereditarilyNonempty (entries i j)) :
      Action.HereditarilyNonempty (.flow m n entries)

/-- A process lattice is **hereditarily non-empty** when it has $m, n > 0$ and all its entries
are hereditarily non-empty actions. -/
def ProcessLattice.HereditarilyNonempty (Λ : ProcessLattice) : Prop :=
  Action.HereditarilyNonempty Λ.toAction

/-- Every hereditarily non-empty action satisfies episodic-inverse duality
$(\delta\langle \alpha \rangle)^* = \delta\langle \alpha^* \rangle$. -/
theorem action_reduction_inspect_epInverse_of_hereditarilyNonempty :
    ∀ {α : Action}, α.HereditarilyNonempty →
      (reduction α.inspect).inv = reduction α.epInverse.inspect := by
  intro α h
  induction h with
  | episodic e =>
    cases e <;> simp
  | @flow m n entries hm hn _ ih =>
    let Λ : ProcessLattice := ⟨m, n, entries⟩
    have hduality : Λ.HasEntryDuality := fun i j => (ih i j).symm
    have hmain := reduction_inspect_epInverse_of_entryDuality hm hn hduality
    rw [Action.inspect_flow, Action.epInverse_flow, Action.inspect_flow]
    exact hmain

/-- **Repaired Proposition 2.2** (`main.tex:273-283`):
For any hereditarily non-empty process lattice $\Lambda$,
$(\delta\langle \Lambda \rangle)^* = \delta\langle \Lambda^* \rangle$. -/
theorem prop_2_2_repaired (Λ : ProcessLattice) (h : Λ.HereditarilyNonempty) :
    (reduction Λ.inspect).inv = reduction Λ.epInverse.inspect := by
  rw [← ProcessLattice.inspect_toAction, ← ProcessLattice.inspect_toAction,
    ProcessLattice.toAction_epInverse]
  exact action_reduction_inspect_epInverse_of_hereditarilyNonempty h

/-- **Repaired Corollary 2.2.1** (`main.tex:285-287`):
For any hereditarily non-empty process lattice $\Lambda$,
$S(\Lambda) = F(\Lambda^*)$ and $F(\Lambda) = S(\Lambda^*)$. -/
theorem cor_2_2_1_repaired (Λ : ProcessLattice) (h : Λ.HereditarilyNonempty) :
    Λ.successCount = Λ.epInverse.failureCount ∧
    Λ.failureCount = Λ.epInverse.successCount := by
  cases h with
  | flow _ _ hentries =>
    refine counts_epInverse_of_entryDuality (fun i j => ?_)
    exact (action_reduction_inspect_epInverse_of_hereditarilyNonempty (hentries i j)).symm

/-- Flat process lattices (with all entries in $\mathrm{ob}(\mathbf{Ep})$ and $m, n > 0$) are
automatically hereditarily non-empty, so Proposition 2.2 and Corollary 2.2.1 hold for them. -/
theorem prop_2_2_of_episodic_entries (Λ : ProcessLattice)
    (hm : 0 < Λ.rows) (hn : 0 < Λ.cols)
    (hflat : ∀ i j, ∃ e : Episodic, Λ.entries i j = .episodic e) :
    (reduction Λ.inspect).inv = reduction Λ.epInverse.inspect ∧
    Λ.successCount = Λ.epInverse.failureCount := by
  have hne : Λ.HereditarilyNonempty :=
    Action.HereditarilyNonempty.flow hm hn (fun i j => by
      rcases hflat i j with ⟨e, he⟩
      rw [he]
      exact Action.HereditarilyNonempty.episodic e)
  exact ⟨prop_2_2_repaired Λ hne, (cor_2_2_1_repaired Λ hne).1⟩

/-- Non-vacuity witness for repaired Proposition 2.2 and Corollary 2.2.1 on a non-trivial nested
$2 \times 2$ process lattice. -/
theorem prop_2_2_repaired_nonvacuity :
    ∃ Λ : ProcessLattice,
      Λ.rows = 2 ∧ Λ.cols = 2 ∧ Λ.HereditarilyNonempty ∧
      (reduction Λ.inspect).inv = reduction Λ.epInverse.inspect ∧
      Λ.successCount = Λ.epInverse.failureCount := by
  let inner : ProcessLattice := ProcessLattice.row 2 (fun _ => .episodic .omegaStar)
  let Λ : ProcessLattice := {
    rows := 2
    cols := 2
    entries := Matrix.of (fun i j =>
      if i.val = 0 ∧ j.val = 0 then inner.toAction
      else if i.val = 1 ∧ j.val = 1 then .episodic .omegaStar
      else .episodic .omega)
  }
  have hinner : inner.HereditarilyNonempty :=
    Action.HereditarilyNonempty.flow Nat.one_pos Nat.zero_lt_two
      (fun _ _ => Action.HereditarilyNonempty.episodic .omegaStar)
  have hΛ : Λ.HereditarilyNonempty := by
    refine Action.HereditarilyNonempty.flow Nat.zero_lt_two Nat.zero_lt_two (fun i j => ?_)
    dsimp only [Λ, Matrix.of_apply]
    split_ifs
    · exact hinner
    · exact Action.HereditarilyNonempty.episodic .omegaStar
    · exact Action.HereditarilyNonempty.episodic .omega
  exact ⟨Λ, rfl, rfl, hΛ, prop_2_2_repaired Λ hΛ, (cor_2_2_1_repaired Λ hΛ).1⟩

end Papers.arxiv_2412_07939

end
