module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeCheckAST
public import «Papers».lipics_mfcs_2024_10.DlogtimeFlatEvalMain
public import «Papers».lipics_mfcs_2024_10.DlogtimeToFO

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dlogtime TM Decider for `foToDlogFam` (`DlogtimeCircuitTM`)

Completes the backward direction of the Barrington–Immerman–Straubing (1990) equivalence:
1. Exact compilation `dclCheckOfSpec allowMaj S` of `dclPred (S.foToDlogFam allowMaj)` over all
   valid DCL queries (`F.dclValid n tag e a b`).
2. `foToDlogFam_isDlogtimeUniform`: `(S.foToDlogFam allowMaj).IsDlogtimeUniform`.
3. `inFAC0_iff_inFOUniformFAC0` and `inFTC0_iff_inFOUniformFTC0` (**Barrington–Immerman–Straubing**
   equivalence between Dlogtime-uniform and `FO(≤, +, ×, BIT)`-uniform `FAC⁰` and `FTC⁰`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Compiling `dclPred (S.foToDlogFam allowMaj)` into `DlogCheck` -/

namespace FOUniformSpec

open TMBlock

private def zerosIcoCheck (useB : Bool) (lo hi : ℕ) : DlogCheck :=
  .all ((List.range (hi - lo)).map (fun i ↦ .slotOp (.eqConst (useB, lo + i) 0)))

private theorem eval_zerosIcoCheck (n B tagCode e' a' b' : ℕ) (useB : Bool) (lo hi : ℕ) :
    (zerosIcoCheck useB lo hi).eval n B tagCode e' a' b' =
      FOUniformSpec.zerosIco B lo hi (if useB then b' else a') := by
  dsimp only [zerosIcoCheck, DlogCheck.eval, FOUniformSpec.zerosIco]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DlogCheck.eval, LeafSlotOp.eval, decide_eq_true_eq,
    Finset.mem_Ico]
  constructor
  · intro h s hlo hshi
    have := h (s - lo) (by omega)
    rwa [show lo + (s - lo) = s by omega] at this
  · intro h i hi_lt
    exact h (lo + i) (by omega) (by omega)

private def eqRangeCheck (hi : ℕ) : DlogCheck :=
  .all ((List.range hi).map (fun s ↦ .slotOp (.eqVar (false, s) (true, s))))

private theorem eval_eqRangeCheck (n B tagCode e' a' b' hi : ℕ) :
    (eqRangeCheck hi).eval n B tagCode e' a' b' = FOUniformSpec.eqRange B hi a' b' := by
  dsimp only [eqRangeCheck, DlogCheck.eval, FOUniformSpec.eqRange]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DlogCheck.eval, LeafSlotOp.eval, decide_eq_true_eq,
    Finset.mem_range]
  rfl

private def passthroughCheck (slotStage st lo : ℕ) : DlogCheck :=
  .all [
    .slotOp (.eqConst (false, slotStage) st),
    .slotOp (.eqConst (true, slotStage) st),
    zerosIcoCheck false lo slotStage,
    zerosIcoCheck true lo slotStage,
    eqRangeCheck lo
  ]

private theorem eval_passthroughCheck (n B tagCode e' a' b' slotStage st lo : ℕ) :
    (passthroughCheck slotStage st lo).eval n B tagCode e' a' b' =
      FOUniformSpec.isPassthroughStage B slotStage st lo a' b' := by
  dsimp only [passthroughCheck, DlogCheck.eval, FOUniformSpec.isPassthroughStage]
  simp only [List.all_cons, List.all_nil, Bool.and_true, DlogCheck.eval, LeafSlotOp.eval,
    eval_zerosIcoCheck, eval_eqRangeCheck, ite_true]
  cases Bool.decEq (decide (binChunk a' B slotStage = st ∧ binChunk b' B slotStage = st)) true <;>
    simp [Bool.and_assoc]

private def checkStage0NodeTrue {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) (subId : Fin (S.flatTable fId).length) : DlogCheck :=
  match (S.flatTable fId)[subId] with
  | ⟨_, .verum⟩ =>
      .all [
        .slotOp (.eqConst (false, S.slotF) fId.1),
        .slotOp (.eqConst (false, S.slotSub) subId.1)
      ]
  | ⟨_, .leaf q loc op⟩ =>
      .all [
        .slotOp (.eqConst (false, S.slotF) fId.1),
        .slotOp (.eqConst (false, S.slotSub) subId.1),
        zerosIcoCheck false (2 + q) S.slotSub,
        .leafOp (fun i ↦ (false, (loc i).2)) op
      ]
  | _ => .const false

private def checkGate0ConstTrue {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : DlogCheck :=
  let stage3Case := .all [
    .slotOp (.eqConst (false, S.slotStage) 3),
    zerosIcoCheck false 0 S.slotStage
  ]
  let nodeChecks : List DlogCheck :=
    (List.finRange (5 + 5 * depth)).flatMap fun fId ↦
      (List.finRange (S.flatTable fId).length).map fun subId ↦
        checkStage0NodeTrue S fId subId
  let stage0Case := .all [
    .slotOp (.eqConst (false, S.slotStage) 0),
    .any nodeChecks
  ]
  .all [
    .ltTwoPow false (S.slotCount * S.expFm),
    .any [stage3Case, stage0Case]
  ]

private def checkGateLayerAndAt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (e : ℕ) : DlogCheck :=
  let H := S.maxFlatHeight
  let body : DlogCheck :=
    if e < H then
      let nodeChecks : List DlogCheck :=
        (List.finRange (5 + 5 * depth)).flatMap fun fId ↦
          (List.finRange (S.flatTable fId).length).map fun subId ↦
            let nd := (S.flatTable fId)[subId]
            if nd.height = e + 1 then
              match nd.kind with
              | .bin true _ _ =>
                  .all [
                    .slotOp (.eqConst (false, S.slotF) fId.1),
                    .slotOp (.eqConst (false, S.slotSub) subId.1)
                  ]
              | .quant _ true _ =>
                  .all [
                    .slotOp (.eqConst (false, S.slotF) fId.1),
                    .slotOp (.eqConst (false, S.slotSub) subId.1)
                  ]
              | _ => .const false
            else .const false
      .all [.slotOp (.eqConst (false, S.slotStage) 0), .any nodeChecks]
    else if e = H then
      .all [
        .any ([4, 5, 6, 7].map (fun st ↦ .slotOp (.eqConst (false, S.slotStage) st))),
        zerosIcoCheck false 2 S.slotStage
      ]
    else if e = H + 1 then
      .const false
    else if e < H + 2 + 4 * depth then
      let step := (e - (H + 2)) % 4
      if step = 0 then
        .all [
          .any [
            .slotOp (.eqConst (false, S.slotStage) 10),
            .slotOp (.eqConst (false, S.slotStage) 12)
          ],
          zerosIcoCheck false 2 S.slotStage
        ]
      else if step = 1 then
        .all [
          .any [
            .slotOp (.eqConst (false, S.slotStage) 15),
            .slotOp (.eqConst (false, S.slotStage) 17)
          ],
          zerosIcoCheck false 1 S.slotStage
        ]
      else if step = 2 then
        let st20_23 : List ℕ := [20, 21, 22, 23]
        let stList := if allowMaj then st20_23 ++ [24, 25] else st20_23
        .all [
          .any (stList.map (fun st ↦ .slotOp (.eqConst (false, S.slotStage) st))),
          zerosIcoCheck false 1 S.slotStage
        ]
      else
        .const false
    else
      .all [
        .slotOp (.eqConst (false, S.slotStage) 0),
        .slotOp (.eqConst (false, S.slotF) 0),
        .slotOp (.eqConst (false, S.slotSub) 0),
        zerosIcoCheck false 1 S.slotSub
      ]
  .all [.ltTwoPow false (S.slotCount * S.expFm), body]

private def checkGateLayerMajAt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (e : ℕ) : DlogCheck :=
  let H := S.maxFlatHeight
  if !allowMaj || e < H + 2 || H + 2 + 4 * depth ≤ e then .const false
  else
    let step := (e - (H + 2)) % 4
    if step = 1 then
      .all [
        .ltTwoPow false (S.slotCount * S.expFm),
        .any [
          .slotOp (.eqConst (false, S.slotStage) 18),
          .slotOp (.eqConst (false, S.slotStage) 19)
        ],
        zerosIcoCheck false 1 S.slotStage
      ]
    else .const false

private def checkStage0Pass {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : DlogCheck :=
  .all [
    .slotOp (.eqConst (false, S.slotStage) 0),
    .slotOp (.eqConst (true, S.slotStage) 0),
    .slotOp (.eqVar (false, S.slotF) (true, S.slotF)),
    .any ((List.range (5 + 5 * depth)).map (fun f ↦ .slotOp (.eqConst (true, S.slotF) f))),
    .slotOp (.eqConst (false, S.slotSub) 0),
    .slotOp (.eqConst (true, S.slotSub) 0),
    .slotOp (.eqVar (false, 0) (true, 0)),
    .slotOp (.eqVar (false, 1) (true, 1)),
    zerosIcoCheck false 2 S.slotSub,
    zerosIcoCheck true 2 S.slotSub
  ]

private def checkEdgeNodeAt {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (e : ℕ)
    (fId : Fin (5 + 5 * depth)) (subId : Fin (S.flatTable fId).length) : DlogCheck :=
  let nd := (S.flatTable fId)[subId]
  if nd.height < e + 1 then
    .all [
      .slotOp (.eqConst (false, S.slotStage) 0),
      .slotOp (.eqConst (false, S.slotF) fId.1),
      .slotOp (.eqConst (true, S.slotF) fId.1),
      .slotOp (.eqConst (false, S.slotSub) subId.1),
      .slotOp (.eqConst (true, S.slotSub) subId.1),
      eqRangeCheck S.slotSub
    ]
  else if nd.height = e + 1 then
    match nd.kind with
    | .bin _ lId rId =>
        .all [
          .slotOp (.eqConst (false, S.slotStage) 0),
          .slotOp (.eqConst (false, S.slotF) fId.1),
          .slotOp (.eqConst (true, S.slotF) fId.1),
          .slotOp (.eqConst (true, S.slotSub) subId.1),
          .any [
            .slotOp (.eqConst (false, S.slotSub) lId),
            .slotOp (.eqConst (false, S.slotSub) rId)
          ],
          eqRangeCheck S.slotSub
        ]
    | .quant q _ bodyId =>
        .all [
          .slotOp (.eqConst (false, S.slotStage) 0),
          .slotOp (.eqConst (false, S.slotF) fId.1),
          .slotOp (.eqConst (true, S.slotF) fId.1),
          .slotOp (.eqConst (false, S.slotSub) bodyId),
          .slotOp (.eqConst (true, S.slotSub) subId.1),
          .slotOp (.eqConst (true, 2 + q) 0),
          eqRangeCheck (2 + q),
          zerosIcoCheck false (2 + q + 1) S.slotSub,
          zerosIcoCheck true (2 + q + 1) S.slotSub
        ]
    | _ => .const false
  else .const false

private def checkEdgeAt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (e : ℕ) : DlogCheck :=
  let H := S.maxFlatHeight
  let s0Pass := checkStage0Pass S
  let s3Pass := passthroughCheck S.slotStage 3 0
  let body : DlogCheck :=
    if e < H then
      let nodeChecks : List DlogCheck :=
        (List.finRange (5 + 5 * depth)).flatMap fun fId ↦
          (List.finRange (S.flatTable fId).length).map fun subId ↦
            checkEdgeNodeAt S e fId subId
      .any [
        .all [.slotOp (.eqConst (true, S.slotStage) 0), .any nodeChecks],
        passthroughCheck S.slotStage 1 1,
        passthroughCheck S.slotStage 2 1,
        s3Pass
      ]
    else if e = H then
      let branchH (stB fA stA : ℕ) : DlogCheck :=
        .all [
          .slotOp (.eqConst (true, S.slotStage) stB),
          .any [
            .all [
              .slotOp (.eqConst (false, S.slotStage) 0),
              .slotOp (.eqConst (false, S.slotF) fA),
              .slotOp (.eqConst (false, S.slotSub) 0),
              .slotOp (.eqVar (false, 0) (true, 0)),
              .slotOp (.eqVar (false, 1) (true, 1)),
              zerosIcoCheck false 2 S.slotSub
            ],
            .all [
              .slotOp (.eqConst (false, S.slotStage) stA),
              .slotOp (.eqVar (false, 0) (true, 1)),
              zerosIcoCheck false 1 S.slotStage
            ]
          ]
        ]
      .any [
        s0Pass,
        s3Pass,
        .all [
          zerosIcoCheck true 2 S.slotStage,
          .any [branchH 4 1 1, branchH 5 2 2, branchH 6 1 2, branchH 7 2 1]
        ]
      ]
    else if e = H + 1 then
      let branchH1 (stB st1 st2 fA : ℕ) : DlogCheck :=
        .all [
          .slotOp (.eqConst (true, S.slotStage) stB),
          .slotOp (.eqVar (false, 0) (true, 0)),
          .any [
            .all [
              .any [
                .slotOp (.eqConst (false, S.slotStage) st1),
                .slotOp (.eqConst (false, S.slotStage) st2)
              ],
              zerosIcoCheck false 2 S.slotStage
            ],
            .all [
              .slotOp (.eqConst (false, S.slotStage) 0),
              .slotOp (.eqConst (false, S.slotF) fA),
              .slotOp (.eqConst (false, S.slotSub) 0),
              .slotOp (.eqConst (false, 1) 0),
              zerosIcoCheck false 2 S.slotSub
            ]
          ]
        ]
      .any [
        s0Pass,
        s3Pass,
        .all [
          zerosIcoCheck true 1 S.slotStage,
          .any [branchH1 8 4 5 3, branchH1 9 6 7 4]
        ]
      ]
    else if e < H + 2 + 4 * depth then
      let eF := (e - (H + 2)) / 4
      let step := (e - (H + 2)) % 4
      let stepBody : DlogCheck :=
        if step = 0 then
          let branchS0 (stB fEdge stVal : ℕ) : DlogCheck :=
            .all [
              .slotOp (.eqConst (true, S.slotStage) stB),
              .any [
                .all [
                  .slotOp (.eqConst (false, S.slotStage) 0),
                  .slotOp (.eqConst (false, S.slotF) fEdge),
                  .slotOp (.eqConst (false, S.slotSub) 0),
                  .slotOp (.eqVar (false, 0) (true, 0)),
                  .slotOp (.eqVar (false, 1) (true, 1)),
                  zerosIcoCheck false 2 S.slotSub
                ],
                .all [
                  .slotOp (.eqConst (false, S.slotStage) stVal),
                  .slotOp (.eqVar (false, 0) (true, 0)),
                  zerosIcoCheck false 1 S.slotStage
                ]
              ]
            ]
          .all [
            zerosIcoCheck true 2 S.slotStage,
            .any [
              branchS0 10 (5 + 5 * eF + 3) 8,
              branchS0 12 (5 + 5 * eF + 3) 9,
              branchS0 11 (5 + 5 * eF + 4) 8,
              branchS0 13 (5 + 5 * eF + 4) 9
            ]
          ]
        else if step = 1 then
          let branchS1 (stB stA : ℕ) : DlogCheck :=
            .all [
              .slotOp (.eqConst (true, S.slotStage) stB),
              .slotOp (.eqConst (false, S.slotStage) stA),
              .slotOp (.eqVar (false, 1) (true, 0)),
              zerosIcoCheck false 2 S.slotStage
            ]
          let majBranches : List DlogCheck :=
            if allowMaj then
              [
                .all [
                  .slotOp (.eqConst (true, S.slotStage) 18),
                  .any [
                    .slotOp (.eqConst (false, S.slotStage) 10),
                    .slotOp (.eqConst (false, S.slotStage) 11)
                  ],
                  .slotOp (.eqVar (false, 1) (true, 0)),
                  zerosIcoCheck false 2 S.slotStage
                ],
                .all [
                  .slotOp (.eqConst (true, S.slotStage) 19),
                  .any [
                    .all [
                      .any [
                        .slotOp (.eqConst (false, S.slotStage) 12),
                        .slotOp (.eqConst (false, S.slotStage) 13)
                      ],
                      .slotOp (.eqVar (false, 1) (true, 0)),
                      zerosIcoCheck false 2 S.slotStage
                    ],
                    .all [
                      .slotOp (.eqConst (false, S.slotStage) 3),
                      zerosIcoCheck false 0 S.slotStage
                    ]
                  ]
                ]
              ]
            else []
          .all [
            zerosIcoCheck true 1 S.slotStage,
            .any ([branchS1 14 10, branchS1 15 11, branchS1 16 12, branchS1 17 13] ++ majBranches)
          ]
        else if step = 2 then
          let branchS2 (stB fA stPrev : ℕ) : DlogCheck :=
            .all [
              .slotOp (.eqConst (true, S.slotStage) stB),
              .any [
                .all [
                  .slotOp (.eqConst (false, S.slotStage) 0),
                  .slotOp (.eqConst (false, S.slotF) fA),
                  .slotOp (.eqConst (false, S.slotSub) 0),
                  .slotOp (.eqConst (false, 1) 0),
                  .slotOp (.eqVar (false, 0) (true, 0)),
                  zerosIcoCheck false 2 S.slotSub
                ],
                .all [
                  .slotOp (.eqConst (false, S.slotStage) stPrev),
                  .slotOp (.eqVar (false, 0) (true, 0)),
                  zerosIcoCheck false 1 S.slotStage
                ]
              ]
            ]
          let majBranches : List DlogCheck :=
            if allowMaj then
              [branchS2 24 (5 + 5 * eF + 2) 18, branchS2 25 (5 + 5 * eF + 2) 19]
            else []
          .all [
            zerosIcoCheck true 1 S.slotStage,
            .any ([
              branchS2 20 (5 + 5 * eF + 1) 14,
              branchS2 21 (5 + 5 * eF) 15,
              branchS2 22 (5 + 5 * eF + 1) 17,
              branchS2 23 (5 + 5 * eF) 16
            ] ++ majBranches)
          ]
        else
          let br8 : DlogCheck :=
            .all [
              .slotOp (.eqConst (true, S.slotStage) 8),
              .any ([
                .slotOp (.eqConst (false, S.slotStage) 20),
                .slotOp (.eqConst (false, S.slotStage) 21)
              ] ++ if allowMaj then [.slotOp (.eqConst (false, S.slotStage) 24)] else []),
              .slotOp (.eqVar (false, 0) (true, 0)),
              zerosIcoCheck false 1 S.slotStage
            ]
          let br9 : DlogCheck :=
            .all [
              .slotOp (.eqConst (true, S.slotStage) 9),
              .any ([
                .slotOp (.eqConst (false, S.slotStage) 22),
                .slotOp (.eqConst (false, S.slotStage) 23)
              ] ++ if allowMaj then [.slotOp (.eqConst (false, S.slotStage) 25)] else []),
              .slotOp (.eqVar (false, 0) (true, 0)),
              zerosIcoCheck false 1 S.slotStage
            ]
          .all [zerosIcoCheck true 1 S.slotStage, .any [br8, br9]]
      .any [s0Pass, s3Pass, stepBody]
    else
      .all [
        .slotOp (.eqConst (true, S.slotStage) 0),
        .slotOp (.eqConst (true, S.slotF) 0),
        .slotOp (.eqConst (true, S.slotSub) 0),
        zerosIcoCheck true 1 S.slotSub,
        .slotOp (.eqVar (false, 0) (true, 0)),
        .any [
          .all [
            .slotOp (.eqConst (false, S.slotStage) 8),
            zerosIcoCheck false 1 S.slotStage
          ],
          .all [
            .slotOp (.eqConst (false, S.slotStage) 0),
            .slotOp (.eqConst (false, S.slotF) 0),
            .slotOp (.eqConst (false, S.slotSub) 0),
            .slotOp (.eqConst (false, 1) 0),
            zerosIcoCheck false 2 S.slotSub
          ]
        ]
      ]
  .all [
    .ltTwoPow false (S.slotCount * S.expFm),
    .ltTwoPow true (S.slotCount * S.expFm),
    body
  ]

/-- Full `DlogCheck` decider for `dclPred (S.foToDlogFam allowMaj)`. -/
private def dclCheckOfSpec {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) : DlogCheck :=
  let layerAndChecks :=
    (List.finRange S.expDepth).map fun e ↦
      .all [.eEq e.1, checkGateLayerAndAt allowMaj S e.1]
  let layerOrChecks :=
    (List.finRange S.expDepth).map fun e ↦
      .all [.eEq e.1, .not (.any [checkGateLayerAndAt allowMaj S e.1,
        checkGateLayerMajAt allowMaj S e.1])]
  let edgeChecks :=
    (List.finRange S.expDepth).map fun e ↦
      .all [.eEq e.1, checkEdgeAt allowMaj S e.1]
  .any [
    .all [.tagEq DCLTag.outLt.code, .ltTwoPow false (baseD0 p deg)],
    .all [
      .tagEq DCLTag.gate0In.code,
      .ltTwoPow false (S.slotCount * S.expFm),
      .slotOp (.eqConst (false, S.slotStage) 1),
      zerosIcoCheck false 1 S.slotStage,
      .slotOp (.eqVar (false, 0) (true, 0))
    ],
    .all [
      .tagEq DCLTag.gate0Not.code,
      .ltTwoPow false (S.slotCount * S.expFm),
      .slotOp (.eqConst (false, S.slotStage) 2),
      zerosIcoCheck false 1 S.slotStage,
      .slotOp (.eqVar (false, 0) (true, 0))
    ],
    .all [.tagEq DCLTag.gate0ConstTrue.code, checkGate0ConstTrue S],
    .all [.tagEq DCLTag.gateLayerAnd.code, .any layerAndChecks],
    .all [.tagEq DCLTag.gateLayerOr.code, .any layerOrChecks],
    .all [.tagEq DCLTag.edge.code, .any edgeChecks]
  ]

/-! ### Semantic Agreement of `dclCheckOfSpec` with `dclPred` -/

private theorem eval_checkStage0NodeTrue {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (tagCode e' a b n : ℕ) (fId : Fin (5 + 5 * depth)) (subId : Fin (S.flatTable fId).length) :
    (checkStage0NodeTrue S fId subId).eval n (S.expFm * (binLen n + 2)) tagCode e' a b = true ↔
      binChunk a (S.expFm * (binLen n + 2)) S.slotF = fId.1 ∧
      binChunk a (S.expFm * (binLen n + 2)) S.slotSub = subId.1 ∧
      match (S.flatTable fId)[subId] with
      | ⟨_, .verum⟩ => True
      | ⟨_, .leaf q loc op⟩ =>
          FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) (2 + q) S.slotSub a = true ∧
            op.eval n (fun i ↦ binChunk a (S.expFm * (binLen n + 2)) (loc i).2) = true
      | _ => False := by
  dsimp only [checkStage0NodeTrue]
  cases hnd : (S.flatTable fId)[subId] with
  | mk ht knd =>
    cases knd with
    | verum =>
      simp [DlogCheck.eval, LeafSlotOp.eval]
    | falsum =>
      simp [DlogCheck.eval]
    | leaf q loc op =>
      simp [DlogCheck.eval, LeafSlotOp.eval, eval_zerosIcoCheck]
    | bin _ _ _ =>
      simp [DlogCheck.eval]
    | quant _ _ _ =>
      simp [DlogCheck.eval]

private theorem eval_checkGate0ConstTrue {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (n tagCode e' a b : ℕ) :
    (checkGate0ConstTrue S).eval n (S.expFm * (binLen n + 2)) tagCode e' a b =
      decide (S.expGate0 n a = .const true) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [checkGate0ConstTrue, DlogCheck.eval, FOUniformSpec.expGate0]
  let B := S.expFm * (binLen n + 2)
  have hB : S.expFm * (binLen n + 2) = B := rfl
  have hm : S.slotCount * S.expFm * (binLen n + 2) = S.slotCount * B := Nat.mul_assoc _ _ _
  simp only [List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true,
    Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ite_false,
    decide_eq_true_eq, DlogCheck.eval, LeafSlotOp.eval, eval_zerosIcoCheck, List.any_eq_true,
    hm, hB]
  by_cases ha : a < 2 ^ (S.slotCount * B)
  · simp only [ha, ↓reduceIte, true_and]
    constructor
    · rintro (⟨hst3, hzs⟩ | ⟨hst0, _, hc, hnode⟩)
      · have hne0 : (3 : ℕ) ≠ 0 := by decide
        have hne1 : (3 : ℕ) ≠ 1 := by decide
        have hne2 : (3 : ℕ) ≠ 2 := by decide
        simp [hst3, hne0, hne1, hne2, hzs]
      · simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hc
        obtain ⟨fId, subId, rfl⟩ := hc
        rw [← hB] at hnode
        rw [eval_checkStage0NodeTrue] at hnode
        simp only [hB] at hnode
        rcases hnode with ⟨hf, hsub, hmatch⟩
        simp only [hst0, ↓reduceIte, fId.isLt, ↓reduceDIte, hf, Fin.eta, subId.isLt, hsub]
        cases hnd : (S.flatTable fId)[subId] with
        | mk ht knd =>
          rw [hnd] at hmatch
          cases knd with
          | verum => rfl
          | falsum => cases hmatch
          | leaf q loc op => simp [hmatch.1, hmatch.2]
          | bin _ _ _ => cases hmatch
          | quant _ _ _ => cases hmatch
    · intro hconst
      by_cases hst0 : binChunk a B S.slotStage = 0
      · right
        refine ⟨hst0, ?_⟩
        simp only [hst0, ↓reduceIte] at hconst
        split_ifs at hconst with hf hsub
        · let fId : Fin (5 + 5 * depth) := ⟨binChunk a B S.slotF, hf⟩
          let subId : Fin (S.flatTable fId).length := ⟨binChunk a B S.slotSub, hsub⟩
          refine ⟨checkStage0NodeTrue S fId subId, ?_, ?_⟩
          · simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
            exact ⟨fId, subId, rfl⟩
          · rw [← hB, eval_checkStage0NodeTrue]
            simp only [hB]
            refine ⟨rfl, rfl, ?_⟩
            have hnd' : (S.flatTable ⟨binChunk a B S.slotF, hf⟩)[binChunk a B S.slotSub] =
                (S.flatTable fId)[subId] := rfl
            rw [hnd'] at hconst
            cases hnd : (S.flatTable fId)[subId] with
            | mk ht knd =>
              rw [hnd] at hconst
              cases knd with
              | verum => trivial
              | falsum => simp at hconst
              | leaf q loc op =>
                dsimp only at hconst
                split_ifs at hconst with hzs
                · simp only [LayeredGateKind.const.injEq] at hconst
                  exact ⟨hzs, hconst⟩
                · simp at hconst
              | bin _ _ _ => simp at hconst
              | quant _ _ _ => simp at hconst
        · simp at hconst
        · simp at hconst
      · by_cases hst1 : binChunk a B S.slotStage = 1
        · simp only [hst0, ↓reduceIte] at hconst
          simp only [hst1, ↓reduceIte] at hconst
          split_ifs at hconst <;> simp at hconst
        · by_cases hst2 : binChunk a B S.slotStage = 2
          · simp only [hst0, hst1, ↓reduceIte] at hconst
            simp only [hst2, ↓reduceIte] at hconst
            split_ifs at hconst <;> simp at hconst
          · by_cases hst3 : binChunk a B S.slotStage = 3
            · left
              simp only [hst0, hst1, hst2, ↓reduceIte] at hconst
              simp only [hst3, ↓reduceIte] at hconst
              split_ifs at hconst with hzs
              · exact ⟨hst3, hzs⟩
              · simp at hconst
            · simp [hst0, hst1, hst2, hst3] at hconst
  · simp [ha]

private theorem eval_checkGateLayerAndAt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (e n tagCode e' a b : ℕ) :
    (checkGateLayerAndAt allowMaj S e).eval n (S.expFm * (binLen n + 2)) tagCode e' a b =
      decide (S.expGateLayer allowMaj n e a = .and) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [checkGateLayerAndAt, DlogCheck.eval, FOUniformSpec.expGateLayer]
  let B := S.expFm * (binLen n + 2)
  let H := S.maxFlatHeight
  have hB : S.expFm * (binLen n + 2) = B := rfl
  have hH : S.maxFlatHeight = H := rfl
  have hm : S.slotCount * S.expFm * (binLen n + 2) = S.slotCount * B := Nat.mul_assoc _ _ _
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.false_eq_true,
    ite_false, decide_eq_true_eq, DlogCheck.eval, hm, hB, hH]
  by_cases ha : a < 2 ^ (S.slotCount * B)
  · simp only [ha, ↓reduceIte, true_and]
    by_cases heH : e < H
    · simp only [heH, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true, decide_eq_true_eq, List.any_eq_true]
      constructor
      · rintro ⟨hst0, _, hc, hnd⟩
        simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hc
        obtain ⟨fId, subId, rfl⟩ := hc
        simp only [hst0, ↓reduceIte]
        split_ifs at hnd with hht
        · cases hk : (S.flatTable fId)[subId].kind with
          | bin b' l r =>
            cases b'
            · rw [hk] at hnd; simp [DlogCheck.eval] at hnd
            · simp only [hk, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hnd
              have hht' : (S.flatTable fId)[(subId : ℕ)].height = e + 1 := hht
              have hk' : (S.flatTable fId)[(subId : ℕ)].kind = .bin true l r := hk
              simp [fId.isLt, hnd.1, subId.isLt, hnd.2, hht', hk']
          | quant q b' body =>
            cases b'
            · rw [hk] at hnd; simp [DlogCheck.eval] at hnd
            · simp only [hk, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hnd
              have hht' : (S.flatTable fId)[(subId : ℕ)].height = e + 1 := hht
              have hk' : (S.flatTable fId)[(subId : ℕ)].kind = .quant q true body := hk
              simp [fId.isLt, hnd.1, subId.isLt, hnd.2, hht', hk']
          | verum => rw [hk] at hnd; simp [DlogCheck.eval] at hnd
          | falsum => rw [hk] at hnd; simp [DlogCheck.eval] at hnd
          | leaf _ _ _ => rw [hk] at hnd; simp [DlogCheck.eval] at hnd
        · simp [DlogCheck.eval] at hnd
      · intro hand
        by_cases hst0 : binChunk a B S.slotStage = 0
        · simp only [hst0, ↓reduceIte] at hand
          split_ifs at hand with hf hsub hht
          · refine ⟨hst0, ?_⟩
            let fId : Fin (5 + 5 * depth) := ⟨binChunk a B S.slotF, hf⟩
            let subId : Fin (S.flatTable fId).length := ⟨binChunk a B S.slotSub, hsub⟩
            refine ⟨_, List.mem_flatMap.mpr ⟨fId, List.mem_finRange _,
              List.mem_map.mpr ⟨subId, List.mem_finRange _, rfl⟩⟩, ?_⟩
            have hht' : (S.flatTable fId)[subId].height = e + 1 := hht
            simp only [hht', ↓reduceIte]
            have hk_eq : (S.flatTable ⟨binChunk a B S.slotF, hf⟩)[
                binChunk a B S.slotSub].kind = (S.flatTable fId)[subId].kind := rfl
            cases hk : (S.flatTable fId)[subId].kind with
            | bin b' l r =>
              rw [hk_eq, hk] at hand
              cases b'
              · simp at hand
              · simp [DlogCheck.eval, LeafSlotOp.eval, fId, subId]
            | quant q b' body =>
              rw [hk_eq, hk] at hand
              cases b'
              · simp at hand
              · simp [DlogCheck.eval, LeafSlotOp.eval, fId, subId]
            | verum => rw [hk_eq, hk] at hand; simp at hand
            | falsum => rw [hk_eq, hk] at hand; simp at hand
            | leaf _ _ _ => rw [hk_eq, hk] at hand; simp at hand
        · simp [hst0] at hand
    · by_cases he_eq : e = H
      · simp only [heH, ↓reduceIte]
        simp only [he_eq, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, List.any_eq_true, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false, eval_zerosIcoCheck]
        constructor
        · rintro ⟨⟨_, ⟨st, hst, rfl⟩, hst_ev⟩, hzs⟩
          simp only [DlogCheck.eval, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq] at hst_ev
          split_ifs with h <;> try rfl
          exfalso; apply h
          refine ⟨?_, hzs⟩
          rcases hst with rfl | rfl | rfl | rfl <;> simp [hst_ev]
        · intro h
          split_ifs at h with hc
          · refine ⟨⟨_, ⟨binChunk a B S.slotStage, hc.1, rfl⟩, ?_⟩, hc.2⟩
            simp [DlogCheck.eval, LeafSlotOp.eval]
      · by_cases he1 : e = H + 1
        · simp only [heH, he_eq, ↓reduceIte]
          simp [he1, DlogCheck.eval]
        · by_cases he_tot : e < H + 2 + 4 * depth
          · simp only [heH, he_eq, he1, he_tot, ↓reduceIte]
            by_cases hst0 : (e - (H + 2)) % 4 = 0
            · simp only [hst0, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                Bool.and_true, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false,
                Bool.or_eq_true, LeafSlotOp.eval, decide_eq_true_eq, eval_zerosIcoCheck]
              split_ifs with h <;> simp_all
            · by_cases hst1 : (e - (H + 2)) % 4 = 1
              · simp only [hst0, ↓reduceIte]
                simp only [hst1, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                  Bool.and_true, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false,
                  Bool.or_eq_true, LeafSlotOp.eval, decide_eq_true_eq, eval_zerosIcoCheck]
                split_ifs with h1 h2 <;> simp_all
              · by_cases hst2 : (e - (H + 2)) % 4 = 2
                · simp only [hst0, hst1, ↓reduceIte]
                  simp only [hst2, ↓reduceIte]
                  cases allowMaj
                  · simp only [Bool.false_eq_true, ↓reduceIte, DlogCheck.eval, List.all_cons,
                      List.all_nil, Bool.and_true, Bool.and_eq_true, List.any_eq_true,
                      List.mem_map, List.mem_cons, List.not_mem_nil, or_false, eval_zerosIcoCheck,
                      false_and, or_false]
                    constructor
                    · rintro ⟨⟨_, ⟨st, hst, rfl⟩, hst_ev⟩, hzs⟩
                      simp only [DlogCheck.eval, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
                        decide_eq_true_eq] at hst_ev
                      split_ifs with h <;> try rfl
                      exfalso; apply h
                      refine ⟨?_, hzs⟩
                      rcases hst with rfl | rfl | rfl | rfl <;> simp [hst_ev]
                    · intro h
                      split_ifs at h with hc
                      · refine ⟨⟨_, ⟨binChunk a B S.slotStage, hc.1, rfl⟩, ?_⟩, hc.2⟩
                        simp [DlogCheck.eval, LeafSlotOp.eval]
                  · simp only [↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                      Bool.and_true, Bool.and_eq_true, List.any_eq_true, List.mem_map,
                      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
                      eval_zerosIcoCheck, true_and]
                    constructor
                    · rintro ⟨⟨_, ⟨st, hst, rfl⟩, hst_ev⟩, hzs⟩
                      simp only [DlogCheck.eval, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
                        decide_eq_true_eq] at hst_ev
                      split_ifs with h <;> try rfl
                      exfalso; apply h
                      refine ⟨?_, hzs⟩
                      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hst_ev]
                    · intro h
                      split_ifs at h with hc
                      · refine ⟨⟨_, ⟨binChunk a B S.slotStage, hc.1, rfl⟩, ?_⟩, hc.2⟩
                        simp [DlogCheck.eval, LeafSlotOp.eval]
                · simp [hst0, hst1, hst2, DlogCheck.eval]
          · simp only [heH, he_eq, he1, he_tot, ↓reduceIte, DlogCheck.eval, List.all_cons,
              List.all_nil, Bool.and_true, Bool.and_eq_true, LeafSlotOp.eval, decide_eq_true_eq,
              eval_zerosIcoCheck]
            split_ifs with h <;> simp_all
  · simp [ha]

private theorem expGateLayer_ne_maj_of_lt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n e a : ℕ) (he : e < S.maxFlatHeight) :
    S.expGateLayer allowMaj n e a ≠ .maj := by
  dsimp only [FOUniformSpec.expGateLayer]
  simp only [he, ↓reduceIte]
  split_ifs <;> simp
  split <;> simp

private theorem eval_checkGateLayerMajAt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (e n tagCode e' a b : ℕ) :
    (checkGateLayerMajAt allowMaj S e).eval n (S.expFm * (binLen n + 2)) tagCode e' a b =
      decide (S.expGateLayer allowMaj n e a = .maj) := by
  apply Bool.eq_iff_iff.mpr
  let H := S.maxFlatHeight
  let B := S.expFm * (binLen n + 2)
  have hB : S.expFm * (binLen n + 2) = B := rfl
  have hH : S.maxFlatHeight = H := rfl
  have hm : S.slotCount * S.expFm * (binLen n + 2) = S.slotCount * B := Nat.mul_assoc _ _ _
  dsimp only [checkGateLayerMajAt]
  by_cases ha : a < 2 ^ (S.slotCount * B)
  · cases allowMaj
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, DlogCheck.eval, Bool.false_eq_true,
        false_iff, decide_eq_true_eq]
      by_cases heH : e < H
      · exact expGateLayer_ne_maj_of_lt false S n e a (by simpa only [hH] using heH)
      · intro h
        dsimp only [FOUniformSpec.expGateLayer] at h
        simp only [hB, hH, ha, ↓reduceIte] at h
        split_ifs at h; simp_all
    · simp only [Bool.not_true, Bool.false_or]
      by_cases he : H + 2 ≤ e ∧ e < H + 2 + 4 * depth
      · have he1 : ¬(e < H + 2) := by omega
        have he2 : ¬(H + 2 + 4 * depth ≤ e) := by omega
        have heH : ¬(e < H) := by omega
        have he_eq : e ≠ H := by omega
        have he_eq1 : e ≠ H + 1 := by omega
        have he_tot : e < H + 2 + 4 * depth := he.2
        have hcond : (decide (e < H + 2) || decide (H + 2 + 4 * depth ≤ e)) = false := by
          simp [he1, he2]
        dsimp only [FOUniformSpec.expGateLayer]
        simp only [hcond, ↓reduceIte, hB, hH, ha, heH, he_eq, he_eq1, he_tot]
        by_cases hst1 : (e - (H + 2)) % 4 = 1
        · simp only [hst1, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true, decide_eq_true_eq, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true, LeafSlotOp.eval, Bool.false_eq_true, eval_zerosIcoCheck,
            hm, ha, true_and]
          split_ifs with h0 h1 h2 <;> simp_all; omega
        · simp only [hst1, ↓reduceIte, DlogCheck.eval, Bool.false_eq_true, false_iff]
          split_ifs <;> simp
      · have hor : e < H + 2 ∨ H + 2 + 4 * depth ≤ e := by omega
        rcases hor with hlt | hge
        · have hcond : (decide (e < H + 2) || decide (H + 2 + 4 * depth ≤ e)) = true := by
            simp [hlt]
          simp only [hH, hcond, ↓reduceIte, DlogCheck.eval, Bool.false_eq_true, false_iff,
            decide_eq_true_eq]
          by_cases heH : e < H
          · exact expGateLayer_ne_maj_of_lt true S n e a (by simpa only [hH] using heH)
          · dsimp only [FOUniformSpec.expGateLayer]
            rcases (by omega : e = H ∨ e = H + 1) with rfl | rfl
            · simp only [hB, hH, ha, ↓reduceIte, lt_irrefl]; split_ifs <;> simp
            · have hne : H + 1 ≠ H := Nat.succ_ne_self H
              have hnlt : ¬(H + 1 < H) := by omega
              simp only [hB, hH, ha, ↓reduceIte, hnlt, hne]; simp
        · have hcond : (decide (e < H + 2) || decide (H + 2 + 4 * depth ≤ e)) = true := by
            simp [hge]
          simp only [hH, hcond, ↓reduceIte, DlogCheck.eval, Bool.false_eq_true, false_iff]
          have heH : ¬(e < H) := by omega
          have he_eq : e ≠ H := by omega
          have he_eq1 : e ≠ H + 1 := by omega
          have he_tot : ¬(e < H + 2 + 4 * depth) := by omega
          dsimp only [FOUniformSpec.expGateLayer]
          simp only [hB, hH, ha, ↓reduceIte, heH, he_eq, he_eq1, he_tot]
          split_ifs <;> simp
  · dsimp only [FOUniformSpec.expGateLayer]
    simp only [hB, ha, ↓reduceIte]
    split_ifs <;>
      simp [DlogCheck.eval, LeafSlotOp.eval, Bool.false_eq_true, hm, ha]

private theorem eval_checkStage0Pass {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (n tagCode e' a b : ℕ) :
    (checkStage0Pass S).eval n (S.expFm * (binLen n + 2)) tagCode e' a b =
      (decide (binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 0 ∧
        binChunk b (S.expFm * (binLen n + 2)) S.slotStage = 0 ∧
        binChunk a (S.expFm * (binLen n + 2)) S.slotF =
          binChunk b (S.expFm * (binLen n + 2)) S.slotF ∧
        binChunk b (S.expFm * (binLen n + 2)) S.slotF < 5 + 5 * depth ∧
        binChunk a (S.expFm * (binLen n + 2)) S.slotSub = 0 ∧
        binChunk b (S.expFm * (binLen n + 2)) S.slotSub = 0 ∧
        binChunk a (S.expFm * (binLen n + 2)) 0 = binChunk b (S.expFm * (binLen n + 2)) 0 ∧
        binChunk a (S.expFm * (binLen n + 2)) 1 = binChunk b (S.expFm * (binLen n + 2)) 1) &&
      FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub a &&
      FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub b) := by
  dsimp only [checkStage0Pass]
  apply Bool.eq_iff_iff.mpr
  simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    LeafSlotOp.eval, ite_true, decide_eq_true_eq, List.any_eq_true, List.mem_map,
    List.mem_range, eval_zerosIcoCheck]
  constructor
  · rintro ⟨ha0, hb0, hf, ⟨_, ⟨f, hf_lt, rfl⟩, hbf⟩, hsa, hsb, h0, h1, hza, hzb⟩
    simp only [DlogCheck.eval, LeafSlotOp.eval, ite_true, decide_eq_true_eq] at hbf
    exact ⟨⟨⟨ha0, hb0, hf, hbf ▸ hf_lt, hsa, hsb, h0, h1⟩, hza⟩, hzb⟩
  · rintro ⟨⟨⟨ha0, hb0, hf, hlt, hsa, hsb, h0, h1⟩, hza⟩, hzb⟩
    refine ⟨ha0, hb0, hf, ⟨_, ⟨_, hlt, rfl⟩, ?_⟩, hsa, hsb, h0, h1, hza, hzb⟩
    simp [DlogCheck.eval, LeafSlotOp.eval]

private theorem eval_checkEdgeAt {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (e n tagCode e' a b : ℕ) :
    (checkEdgeAt allowMaj S e).eval n (S.expFm * (binLen n + 2)) tagCode e' a b =
      S.expEdge allowMaj n e a b := by
  let B := S.expFm * (binLen n + 2)
  let H := S.maxFlatHeight
  have hB : S.expFm * (binLen n + 2) = B := rfl
  have hH : S.maxFlatHeight = H := rfl
  have hm : S.slotCount * S.expFm * (binLen n + 2) = S.slotCount * B := Nat.mul_assoc _ _ _
  apply Bool.eq_iff_iff.mpr
  dsimp only [checkEdgeAt, FOUniformSpec.expEdge]
  simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte, hm, hB, hH]
  by_cases hab : a < 2 ^ (S.slotCount * B) ∧ b < 2 ^ (S.slotCount * B)
  · simp only [hab.1, hab.2, ↓reduceIte, true_and]
    by_cases heH : e < H
    · simp only [heH, ↓reduceIte, DlogCheck.eval, List.any_cons, List.any_nil, Bool.or_false,
        List.all_cons, List.all_nil, Bool.and_true, LeafSlotOp.eval, eval_passthroughCheck]
      by_cases hstB0 : binChunk b B S.slotStage = 0
      · simp only [hstB0, ↓reduceIte, decide_true, Bool.true_and]
        have hpass1 : isPassthroughStage B S.slotStage 1 1 a b = false := by
          simp [isPassthroughStage, hstB0]
        have hpass2 : isPassthroughStage B S.slotStage 2 1 a b = false := by
          simp [isPassthroughStage, hstB0]
        have hpass3 : isPassthroughStage B S.slotStage 3 0 a b = false := by
          simp [isPassthroughStage, hstB0]
        simp only [hpass1, hpass2, hpass3, Bool.or_false, List.any_eq_true]
        constructor
        · rintro ⟨_, hc, hnd⟩
          simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hc
          obtain ⟨fId, subId, rfl⟩ := hc
          dsimp only [checkEdgeNodeAt] at hnd
          split_ifs at hnd with h1 h2
          · simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq, eval_eqRangeCheck] at hnd
            have h1' : (S.flatTable fId)[(subId : ℕ)].height ≤ e := Nat.lt_succ_iff.mp h1
            simp [fId.isLt, hnd.2.2.1, subId.isLt, hnd.2.2.2.2.1, h1', hnd.1, hnd.2.1,
              hnd.2.2.2.1, hnd.2.2.2.2.2]
          · have h1_nat : ¬(S.flatTable fId)[(subId : ℕ)].height < e + 1 := h1
            have h2' : (S.flatTable fId)[(subId : ℕ)].height = e + 1 := h2
            cases hk : (S.flatTable fId)[subId].kind with
            | bin op l r =>
              simp only [hk, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                eval_eqRangeCheck] at hnd
              have hk' : (S.flatTable fId)[(subId : ℕ)].kind = .bin op l r := hk
              simp [fId.isLt, hnd.2.2.1, subId.isLt, hnd.2.2.2.1, h2', hk',
                hnd.1, hnd.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2]
            | quant q isA body =>
              simp only [hk, DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq, eval_eqRangeCheck, eval_zerosIcoCheck] at hnd
              have hk' : (S.flatTable fId)[(subId : ℕ)].kind = .quant q isA body := hk
              simp [fId.isLt, hnd.2.2.1, subId.isLt, hnd.2.2.2.2.1, h2', hk',
                hnd.1, hnd.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1,
                hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2]
            | verum => rw [hk] at hnd; simp [DlogCheck.eval] at hnd
            | falsum => rw [hk] at hnd; simp [DlogCheck.eval] at hnd
            | leaf _ _ _ => rw [hk] at hnd; simp [DlogCheck.eval] at hnd
          · simp [DlogCheck.eval] at hnd
        · intro hedge
          by_cases hf : binChunk b B S.slotF < 5 + 5 * depth
          · simp only [hf, ↓reduceDIte] at hedge
            let fId : Fin (5 + 5 * depth) := ⟨binChunk b B S.slotF, hf⟩
            by_cases hsB : binChunk b B S.slotSub <
                (S.flatTable ⟨binChunk b B S.slotF, hf⟩).length
            · simp only [hsB, ↓reduceDIte] at hedge
              let subId : Fin (S.flatTable fId).length := ⟨binChunk b B S.slotSub, hsB⟩
              by_cases h1 : (S.flatTable fId)[subId].height < e + 1
              · have h1' : (S.flatTable ⟨binChunk b B S.slotF, hf⟩)[
                    binChunk b B S.slotSub].height < e + 1 := h1
                simp only [h1', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hedge
                refine ⟨checkEdgeNodeAt S e fId subId, ?_, ?_⟩
                · simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
                  exact ⟨fId, subId, rfl⟩
                · dsimp only [checkEdgeNodeAt]
                  simp only [h1, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                    Bool.and_true, Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true,
                    decide_eq_true_eq, eval_eqRangeCheck]
                  exact ⟨hedge.1.1, hedge.1.2.1, rfl, hedge.1.2.2, rfl, hedge.2⟩
              · have h1' : ¬(S.flatTable ⟨binChunk b B S.slotF, hf⟩)[
                    binChunk b B S.slotSub].height < e + 1 := h1
                by_cases h2 : (S.flatTable fId)[subId].height = e + 1
                · have h2' : (S.flatTable ⟨binChunk b B S.slotF, hf⟩)[
                      binChunk b B S.slotSub].height = e + 1 := h2
                  simp only [h2', ↓reduceIte] at hedge
                  refine ⟨checkEdgeNodeAt S e fId subId, ?_, ?_⟩
                  · simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
                    exact ⟨fId, subId, rfl⟩
                  · dsimp only [checkEdgeNodeAt]
                    simp only [↓reduceIte, h2]
                    have hk_eq : (S.flatTable ⟨binChunk b B S.slotF, hf⟩)[
                        binChunk b B S.slotSub].kind = (S.flatTable fId)[subId].kind := rfl
                    cases hk : (S.flatTable fId)[subId].kind with
                    | bin op l r =>
                      rw [hk_eq, hk] at hedge
                      simp only [Nat.lt_irrefl, ↓reduceIte, Bool.and_eq_true,
                        decide_eq_true_eq] at hedge
                      simp [DlogCheck.eval, LeafSlotOp.eval, eval_eqRangeCheck, fId, subId, hedge]
                    | quant q isA body =>
                      rw [hk_eq, hk] at hedge
                      simp only [Nat.lt_irrefl, ↓reduceIte, Bool.and_eq_true,
                        decide_eq_true_eq] at hedge
                      simp [DlogCheck.eval, LeafSlotOp.eval, eval_eqRangeCheck, eval_zerosIcoCheck,
                        fId, subId, hedge]
                    | verum => rw [hk_eq, hk] at hedge; simp at hedge
                    | falsum => rw [hk_eq, hk] at hedge; simp at hedge
                    | leaf _ _ _ => rw [hk_eq, hk] at hedge; simp at hedge
                · have h2' : (S.flatTable ⟨binChunk b B S.slotF, hf⟩)[
                      binChunk b B S.slotSub].height ≠ e + 1 := h2
                  simp [h1', h2'] at hedge
            · simp [hsB] at hedge
          · simp [hf] at hedge
      · by_cases hstB1 : binChunk b B S.slotStage = 1
        · simp [hstB1, isPassthroughStage]
        · by_cases hstB2 : binChunk b B S.slotStage = 2
          · simp [hstB2, isPassthroughStage]
          · by_cases hstB3 : binChunk b B S.slotStage = 3
            · simp [hstB3, isPassthroughStage]
            · simp [hstB0, hstB1, hstB2, hstB3, isPassthroughStage]
    · have hs0 := eval_checkStage0Pass S n tagCode e' a b
      simp only [hB] at hs0
      by_cases he_eq : e = H
      · simp only [heH, ↓reduceIte]
        simp only [he_eq, ↓reduceIte, DlogCheck.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true, hs0, eval_passthroughCheck, or_assoc]
        apply or_congr_right; apply or_congr_right
        simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          eval_zerosIcoCheck, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        apply and_congr_right'
        by_cases h4 : binChunk b B S.slotStage = 4
        · simp [h4, and_assoc]
        · by_cases h5 : binChunk b B S.slotStage = 5
          · simp [h5, and_assoc]
          · by_cases h6 : binChunk b B S.slotStage = 6
            · simp [h6, and_assoc]
            · by_cases h7 : binChunk b B S.slotStage = 7
              · simp [h7, and_assoc]
              · simp [h4, h5, h6, h7]
      · by_cases he1 : e = H + 1
        · simp only [heH, he_eq, ↓reduceIte]
          simp only [he1, ↓reduceIte, DlogCheck.eval, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true, hs0, eval_passthroughCheck, or_assoc]
          apply or_congr_right; apply or_congr_right
          simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            eval_zerosIcoCheck, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
            LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          apply and_congr_right'
          by_cases h8 : binChunk b B S.slotStage = 8
          · let P :=
              (binChunk a B S.slotStage = 4 ∨ binChunk a B S.slotStage = 5) ∧
                zerosIco B 2 S.slotStage a = true ∨
              binChunk a B S.slotStage = 0 ∧ binChunk a B S.slotF = 3 ∧
                binChunk a B S.slotSub = 0 ∧ binChunk a B 1 = 0 ∧
                  zerosIco B 2 S.slotSub a = true
            simpa [h8, and_assoc] using
              (and_comm :
                (binChunk a B 0 = binChunk b B 0 ∧ P) ↔ (P ∧ binChunk a B 0 = binChunk b B 0))
          · by_cases h9 : binChunk b B S.slotStage = 9
            · let P :=
                (binChunk a B S.slotStage = 6 ∨ binChunk a B S.slotStage = 7) ∧
                  zerosIco B 2 S.slotStage a = true ∨
                binChunk a B S.slotStage = 0 ∧ binChunk a B S.slotF = 4 ∧
                  binChunk a B S.slotSub = 0 ∧ binChunk a B 1 = 0 ∧
                    zerosIco B 2 S.slotSub a = true
              simpa [h8, h9, and_assoc] using
                (and_comm :
                  (binChunk a B 0 = binChunk b B 0 ∧ P) ↔ (P ∧ binChunk a B 0 = binChunk b B 0))
            · simp [h8, h9]
        · by_cases he_tot : e < H + 2 + 4 * depth
          · simp only [heH, he_eq, he1, he_tot, ↓reduceIte, DlogCheck.eval, List.any_cons,
              List.any_nil, Bool.or_false, Bool.or_eq_true, hs0, eval_passthroughCheck, or_assoc]
            apply or_congr_right; apply or_congr_right
            clear hs0 hB hH hm
            by_cases hst0 : (e - (H + 2)) % 4 = 0
            · simp only [hst0, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                Bool.and_true, Bool.and_eq_true, eval_zerosIcoCheck, List.any_cons, List.any_nil,
                Bool.or_false, Bool.or_eq_true, LeafSlotOp.eval, Bool.false_eq_true,
                decide_eq_true_eq]
              apply and_congr_right'
              split_ifs <;> simp_all [and_assoc]
            · by_cases hst1 : (e - (H + 2)) % 4 = 1
              · simp only [hst0, ↓reduceIte]
                simp only [hst1, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                  Bool.and_true, Bool.and_eq_true, eval_zerosIcoCheck]
                apply and_congr_right'
                cases allowMaj
                · simp only [Bool.false_eq_true, false_and, ↓reduceIte, List.append_nil,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.all_cons,
                    List.all_nil, Bool.and_true, Bool.and_eq_true, DlogCheck.eval, LeafSlotOp.eval,
                    eval_zerosIcoCheck, decide_eq_true_eq]
                  split_ifs <;> simp [*, and_assoc]
                · simp only [Bool.false_eq_true, ↓reduceIte, true_and, List.cons_append,
                    List.nil_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, DlogCheck.eval,
                    LeafSlotOp.eval, eval_zerosIcoCheck, decide_eq_true_eq]
                  split_ifs <;> simp [*, and_assoc]
              · by_cases hst2 : (e - (H + 2)) % 4 = 2
                · simp only [hst0, hst1, ↓reduceIte]
                  simp only [hst2, ↓reduceIte, DlogCheck.eval, List.all_cons, List.all_nil,
                    Bool.and_true, Bool.and_eq_true, eval_zerosIcoCheck]
                  apply and_congr_right'
                  cases allowMaj
                  · simp only [Bool.false_eq_true, false_and, ↓reduceIte,
                      List.append_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, DlogCheck.eval,
                      LeafSlotOp.eval, eval_zerosIcoCheck, decide_eq_true_eq]
                    split_ifs <;> simp [*, and_assoc]
                  · simp only [Bool.false_eq_true, ↓reduceIte, true_and, List.cons_append,
                      List.nil_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, DlogCheck.eval,
                      LeafSlotOp.eval, eval_zerosIcoCheck, decide_eq_true_eq]
                    split_ifs <;> simp [*, and_assoc]
                · simp only [hst0, hst1, hst2, ↓reduceIte, DlogCheck.eval, List.all_cons,
                    List.all_nil, Bool.and_true, Bool.and_eq_true, eval_zerosIcoCheck,
                    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, LeafSlotOp.eval,
                    Bool.false_eq_true, decide_eq_true_eq]
                  apply and_congr_right'
                  cases allowMaj
                  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.any_cons,
                      List.any_nil, Bool.or_false, Bool.or_eq_true, DlogCheck.eval,
                      LeafSlotOp.eval, decide_eq_true_eq]
                    split_ifs <;> simp [*, and_assoc]
                  · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, DlogCheck.eval,
                      LeafSlotOp.eval, decide_eq_true_eq]
                    split_ifs <;> simp [*, and_assoc]
          · simp only [heH, he_eq, he1, he_tot, ↓reduceIte, DlogCheck.eval, List.all_cons,
              List.all_nil, Bool.and_true, Bool.and_eq_true, LeafSlotOp.eval, Bool.false_eq_true,
              decide_eq_true_eq, eval_zerosIcoCheck, List.any_cons, List.any_nil, Bool.or_false,
              Bool.or_eq_true]
            split_ifs with h
            · rcases h with ⟨h1, h2, h3, h4⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h1, h2, h3, h4,
                true_and, and_assoc]
              exact and_comm
            · simp only [iff_false]
              exact fun ⟨h1, h2, h3, h4, _⟩ ↦ h ⟨h1, h2, h3, h4⟩
  · simp only [hab, ↓reduceIte, Bool.false_eq_true, iff_false]
    rintro ⟨ha, hb, -⟩
    exact hab ⟨ha, hb⟩

private theorem decide_tagCode_eq (t₁ t₂ : DCLTag) :
    decide (t₁.code = t₂.code) = decide (t₁ = t₂) := by
  cases t₁ <;> cases t₂ <;> rfl

private theorem expGate0_eq_input_iff {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (n a b : ℕ) (hbpn : b < p * n) :
    S.expGate0 n a = .input b ↔
      a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) ∧
      binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 1 ∧
      FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a = true ∧
      binChunk a (S.expFm * (binLen n + 2)) 0 = b := by
  dsimp only [FOUniformSpec.expGate0]
  constructor
  · intro h
    by_cases hapow : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
    · by_cases hst0 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 0
      · simp only [hapow, hst0, ↓reduceIte] at h
        split_ifs at h with hf hsub
        · cases hnd : (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩)[
              binChunk a (S.expFm * (binLen n + 2)) S.slotSub] with
          | mk ht knd =>
            rw [hnd] at h
            cases knd <;> dsimp only at h
            case leaf q loc op => split_ifs at h
            all_goals simp at h
      · by_cases hst1 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 1
        · simp only [hapow, hst0, ↓reduceIte] at h
          simp only [hst1, ↓reduceIte] at h
          split_ifs at h with hzs
          · refine ⟨hapow, hst1, hzs, ?_⟩
            simpa using h
        · simp only [hapow, hst0, ↓reduceIte] at h
          simp only [hst1, ↓reduceIte] at h
          split_ifs at h
    · simp [hapow] at h
  · rintro ⟨hapow, hst1, hzs, h0⟩
    simp [hapow, hst1, hzs, h0, hbpn]

private theorem expGate0_eq_not_iff {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (n a b : ℕ) (hbpn : b < p * n) :
    S.expGate0 n a = .not b ↔
      a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) ∧
      binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 2 ∧
      FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a = true ∧
      binChunk a (S.expFm * (binLen n + 2)) 0 = b := by
  dsimp only [FOUniformSpec.expGate0]
  constructor
  · intro h
    by_cases hapow : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
    · by_cases hst0 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 0
      · simp only [hapow, hst0, ↓reduceIte] at h
        split_ifs at h with hf hsub
        · cases hnd : (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩)[
              binChunk a (S.expFm * (binLen n + 2)) S.slotSub] with
          | mk ht knd =>
            rw [hnd] at h
            cases knd <;> dsimp only at h
            case leaf q loc op => split_ifs at h
            all_goals simp at h
      · by_cases hst1 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 1
        · simp only [hapow, hst0, ↓reduceIte] at h
          simp only [hst1, ↓reduceIte] at h
          split_ifs at h
        · by_cases hst2 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 2
          · simp only [hapow, hst0, ↓reduceIte] at h
            simp only [hst1, ↓reduceIte] at h
            simp only [hst2, ↓reduceIte] at h
            split_ifs at h with hzs
            · refine ⟨hapow, hst2, hzs, ?_⟩
              simpa using h
          · simp only [hapow, hst0, ↓reduceIte] at h
            simp only [hst1, ↓reduceIte] at h
            simp only [hst2, ↓reduceIte] at h
            split_ifs at h
    · simp [hapow] at h
  · rintro ⟨hapow, hst2, hzs, h0⟩
    simp [hapow, hst2, hzs, h0, hbpn]

private theorem eval_dclCheckOfSpec {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (tag : DCLTag) (e e' a b : ℕ)
    (hv : (S.foToDlogFam allowMaj).dclValid n tag e a b)
    (he' : (tag = .gateLayerAnd ∨ tag = .gateLayerOr ∨ tag = .edge) → e' = e) :
    (dclCheckOfSpec allowMaj S).eval n (S.expFm * (binLen n + 2)) tag.code e' a b =
      (S.foToDlogFam allowMaj).dclPred n tag e a b := by
  set F := S.foToDlogFam allowMaj
  dsimp only [dclCheckOfSpec, DlogCheck.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_cons, List.any_nil, Bool.or_false, List.all_cons, List.all_nil,
    Bool.and_true, DlogCheck.eval, decide_tagCode_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  cases tag with
  | outLt =>
    have ha : a < (F.circ n).width := hv.1
    simp only [reduceCtorEq, false_and, true_and, or_false,
      LayeredCircuitFam.dclPred, ha, decide_eq_true_eq]
    simp [F, foToDlogFam]
  | gate0In =>
    rcases hv with ⟨ha, hbpn⟩
    have hb_lt_B : b < 2 ^ (S.expFm * (binLen n + 2)) := by
      have h1 := pn_lt_two_pow_baseD0 p deg n
      have h2 := S.two_baseD0_le_compKDeg
      have h3 := S.compKDeg_mul_le_expFm
      have hpow : 2 ^ (baseD0 p deg * (binLen n + 2)) ≤ 2 ^ (S.expFm * (binLen n + 2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
      exact lt_of_lt_of_le hbpn (le_trans (le_of_lt h1) hpow)
    have hb_chunk : binChunk b (S.expFm * (binLen n + 2)) 0 = b := by
      simp [binChunk, Nat.mod_eq_of_lt hb_lt_B]
    have hm : S.slotCount * S.expFm * (binLen n + 2) =
        S.slotCount * (S.expFm * (binLen n + 2)) := Nat.mul_assoc _ _ _
    simp only [reduceCtorEq, false_and, true_and, false_or, or_false,
      LayeredCircuitFam.dclPred, ha, ↓reduceDIte, hbpn, decide_eq_true_eq]
    simp only [LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte, eval_zerosIcoCheck,
      hb_chunk, hm, decide_eq_true_eq, F, foToDlogFam]
    exact (expGate0_eq_input_iff S n a b hbpn).symm
  | gate0Not =>
    rcases hv with ⟨ha, hbpn⟩
    have hb_lt_B : b < 2 ^ (S.expFm * (binLen n + 2)) := by
      have h1 := pn_lt_two_pow_baseD0 p deg n
      have h2 := S.two_baseD0_le_compKDeg
      have h3 := S.compKDeg_mul_le_expFm
      have hpow : 2 ^ (baseD0 p deg * (binLen n + 2)) ≤ 2 ^ (S.expFm * (binLen n + 2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
      exact lt_of_lt_of_le hbpn (le_trans (le_of_lt h1) hpow)
    have hb_chunk : binChunk b (S.expFm * (binLen n + 2)) 0 = b := by
      simp [binChunk, Nat.mod_eq_of_lt hb_lt_B]
    have hm : S.slotCount * S.expFm * (binLen n + 2) =
        S.slotCount * (S.expFm * (binLen n + 2)) := Nat.mul_assoc _ _ _
    simp only [reduceCtorEq, false_and, true_and, false_or, or_false,
      LayeredCircuitFam.dclPred, ha, ↓reduceDIte, hbpn, decide_eq_true_eq]
    simp only [LeafSlotOp.eval, Bool.false_eq_true, ↓reduceIte, eval_zerosIcoCheck,
      hb_chunk, hm, decide_eq_true_eq, F, foToDlogFam]
    exact (expGate0_eq_not_iff S n a b hbpn).symm
  | gate0ConstTrue =>
    have ha : a < (F.circ n).width := hv.1
    simp only [reduceCtorEq, false_and, true_and, false_or, or_false,
      LayeredCircuitFam.dclPred, ha, ↓reduceDIte, decide_eq_true_eq]
    rw [eval_checkGate0ConstTrue]
    simp [F, foToDlogFam]
  | gateLayerAnd =>
    rcases hv with ⟨he, ha, _⟩
    rw [he' (Or.inl rfl)]
    have he_exp : e < S.expDepth := he
    simp only [reduceCtorEq, false_and, true_and, false_or, or_false,
      LayeredCircuitFam.dclPred, he, ↓reduceDIte, ha, decide_eq_true_eq]
    dsimp only [F, foToDlogFam]
    simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨ev, rfl⟩, h⟩
      simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, eval_checkGateLayerAndAt] at h
      obtain ⟨hev, hand⟩ := h
      rw [hev]; exact hand
    · intro hand
      refine ⟨_, ⟨⟨e, he_exp⟩, rfl⟩, ?_⟩
      simp [DlogCheck.eval, eval_checkGateLayerAndAt, hand]
  | gateLayerOr =>
    rcases hv with ⟨he, ha, _⟩
    rw [he' (Or.inr (Or.inl rfl))]
    have he_exp : e < S.expDepth := he
    simp only [reduceCtorEq, false_and, true_and, false_or, or_false,
      LayeredCircuitFam.dclPred, he, ↓reduceDIte, ha, decide_eq_true_eq]
    dsimp only [F, foToDlogFam]
    simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨ev, rfl⟩, h⟩
      simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff,
        eval_checkGateLayerAndAt, eval_checkGateLayerMajAt, decide_eq_true_eq,
        decide_eq_false_iff_not] at h
      obtain ⟨hev, hneA, hneM⟩ := h
      rw [hev]
      rcases (expGateLayer_spec allowMaj S n ev.1 a).1 with h | h | h
      · exact absurd h hneA
      · exact h
      · exact absurd h hneM
    · intro hor
      refine ⟨_, ⟨⟨e, he_exp⟩, rfl⟩, ?_⟩
      simp [DlogCheck.eval, eval_checkGateLayerAndAt, eval_checkGateLayerMajAt, hor]
  | edge =>
    rcases hv with ⟨he, ha, hb⟩
    rw [he' (Or.inr (Or.inr rfl))]
    have he_exp : e < S.expDepth := he
    simp only [reduceCtorEq, false_and, true_and, false_or,
      LayeredCircuitFam.dclPred, he, ↓reduceDIte, ha, hb]
    dsimp only [F, foToDlogFam]
    simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨ev, rfl⟩, h⟩
      simp only [DlogCheck.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, eval_checkEdgeAt] at h
      obtain ⟨hev, hedge⟩ := h
      rw [hev]; exact hedge
    · intro hedge
      refine ⟨_, ⟨⟨e, he_exp⟩, rfl⟩, ?_⟩
      simp [DlogCheck.eval, eval_checkEdgeAt, hedge]

private theorem foToDlogFam_uniform_of_check {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (chk : DlogCheck)
    (heval : ∀ n tag e e' a b, (S.foToDlogFam allowMaj).dclValid n tag e a b →
      ((tag = .gateLayerAnd ∨ tag = .gateLayerOr ∨ tag = .edge) → e' = e) →
      chk.eval n (S.expFm * (binLen n + 2)) tag.code e' a b =
        (S.foToDlogFam allowMaj).dclPred n tag e a b) :
    (S.foToDlogFam allowMaj).IsDlogtimeUniform := by
  let F := S.foToDlogFam allowMaj
  let wE := F.dclDepthWidth
  let wA0 := 2 * (F.deg + 1) + binLen p + 2
  let wA1 := F.deg + 1
  let fm := S.expFm
  let blk : TMBlock leafK := seq (parseDCLHeader wE wA0 wA1 fm) chk.compile
  let M : RandomAccessTM leafK :=
    toRandomAccessTM blk (fun ws _ ↦ decide (ws lfOutF = .blank))
  let c : ℕ := parseDCLHeaderConst wE wA0 wA1 fm + chk.constBound wE wA0 wA1 fm + 2
  refine ⟨leafK, M, c, fun n tag e a b hv ↦ ?_⟩
  have hpow_a : a < 2 ^ F.dclArgWidth n := by
    apply F.lt_two_pow_dclArgWidth
    have ha : a < (F.circ n).width := by
      cases tag with
      | outLt | gate0In | gate0Not | gate0ConstTrue => exact hv.1
      | gateLayerAnd | gateLayerOr | edge => exact hv.2.1
    rw [F.hwidth n] at ha
    omega
  have hpow_b : b < 2 ^ F.dclArgWidth n := by
    apply F.lt_two_pow_dclArgWidth
    cases tag with
    | outLt => simp [hv.2]
    | gate0In => have := hv.2; omega
    | gate0Not => have := hv.2; omega
    | gate0ConstTrue => simp [hv.2]
    | gateLayerAnd => simp [hv.2.2]
    | gateLayerOr => simp [hv.2.2]
    | edge =>
      have hb := hv.2.2
      rw [F.hwidth n] at hb
      omega
  let e' : ℕ := match tag with
    | .gateLayerAnd | .gateLayerOr | .edge => e
    | _ => e % 2 ^ F.dclDepthWidth
  have hpow_e' : e' < 2 ^ F.dclDepthWidth := by
    cases tag with
    | outLt | gate0In | gate0Not | gate0ConstTrue =>
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    | gateLayerAnd | gateLayerOr | edge =>
      exact F.lt_two_pow_dclDepthWidth (le_of_lt hv.1)
  have hinp_eq : F.dclInput n tag e a b = F.dclInput n tag e' a b := by
    cases tag with
    | gateLayerAnd | gateLayerOr | edge => rfl
    | outLt | gate0In | gate0Not | gate0ConstTrue =>
      funext addr
      dsimp only [LayeredCircuitFam.dclInput]
      by_cases h1 : addr < n
      · simp [h1]
      · by_cases h2 : addr = n
        · simp [h2]
        · by_cases h3 : addr - (n + 1) < 3
          · simp [h1, h2, h3]
          · by_cases h4 : addr - (n + 1) < 3 + F.dclDepthWidth
            · have hlt : addr - (n + 1) - 3 < F.dclDepthWidth := by omega
              have hbit : bitOf e (addr - (n + 1) - 3) =
                  bitOf (e % 2 ^ F.dclDepthWidth) (addr - (n + 1) - 3) := by
                simp [bitOf, Nat.testBit_mod_two_pow, hlt]
              simp [h1, h2, h3, h4, e', hbit]
            · simp [h1, h2, h3, h4]
  obtain ⟨ts', hinv, hhdr⟩ := haltsWith_parseDCLHeader F fm n tag e' a b hpow_e' hpow_a hpow_b
  have hwA_eq : F.dclArgWidth n = wA0 + wA1 * binLen n := by
    dsimp only [LayeredCircuitFam.dclArgWidth, wA0, wA1]
    ring
  rw [hwA_eq] at hinv
  have hchk := DlogCheck.haltsWith_compile wE wA0 wA1 fm S.expFm_pos n tag e' a b
    (F.dclInput n tag e' a b) ts' hinv chk
  have hseq := haltsWith_seq_any hhdr (fun t₁ ↦ hchk t₁)
  have hc_ge2 : 2 ≤ c * (binLen n + 1) := by
    have h2c : 2 ≤ c := by dsimp only [c]; omega
    exact le_trans h2c (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hbd_le : parseDCLHeaderConst wE wA0 wA1 fm * (binLen n + 1) +
      chk.constBound wE wA0 wA1 fm * (binLen n + 1) ≤ c * (binLen n + 1) - 2 := by
    have h1 : 1 ≤ binLen n + 1 := Nat.succ_pos _
    have hc_eq : c * (binLen n + 1) =
        (parseDCLHeaderConst wE wA0 wA1 fm + chk.constBound wE wA0 wA1 fm) * (binLen n + 1) +
          2 * (binLen n + 1) := by
      dsimp only [c]; ring
    rw [hc_eq, Nat.add_sub_assoc (by omega), Nat.add_mul]
    exact Nat.le_add_right _ _
  have hseq_bd := haltsWith_mono hseq hbd_le
  have hdec := decidesIn_toRandomAccessTM blk (fun ws _ ↦ decide (ws lfOutF = .blank)) hseq_bd
  have hT_eq : c * (binLen n + 1) - 2 + 2 = c * (binLen n + 1) := Nat.sub_add_cancel hc_ge2
  rw [hT_eq] at hdec
  have hacc : decide ((setWorkTape ts' lfOutF (flagSym (chk.eval n (fm * (binLen n + 2))
      tag.code e' a b)) 0).workTapes lfOutF
      ((setWorkTape ts' lfOutF (flagSym (chk.eval n (fm * (binLen n + 2))
        tag.code e' a b)) 0).workHeads lfOutF) = .blank) =
      chk.eval n (fm * (binLen n + 2)) tag.code e' a b := by
    simp only [setWorkTape]
    cases chk.eval n (fm * (binLen n + 2)) tag.code e' a b <;> simp [flagSym]
  rw [hacc] at hdec
  have hev : chk.eval n (fm * (binLen n + 2)) tag.code e' a b = F.dclPred n tag e a b := by
    refine heval n tag e e' a b hv ?_
    intro htag
    rcases htag with rfl | rfl | rfl <;> rfl
  rw [hev] at hdec
  rwa [hinp_eq]

/-- **Barrington–Immerman–Straubing (1990), uniformity of expanded circuit**:
for any `FO(≤, +, ×, BIT)`-uniform specification `S`, the expanded circuit family
`S.foToDlogFam allowMaj` is Dlogtime-uniform (`IsDlogtimeUniform`). -/
theorem foToDlogFam_isDlogtimeUniform {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) : (S.foToDlogFam allowMaj).IsDlogtimeUniform :=
  foToDlogFam_uniform_of_check allowMaj S (dclCheckOfSpec allowMaj S)
    (eval_dclCheckOfSpec allowMaj S)

end FOUniformSpec

/-! ### Barrington–Immerman–Straubing Equivalence
  (`InFAC0 ↔ InFOUniformFAC0`, `InFTC0 ↔ InFOUniformFTC0`) -/

/-- **Barrington–Immerman–Straubing (1990), backward direction for `FAC⁰`**: every
`FO(≤, +, ×, BIT)`-uniform `FAC⁰` function is Dlogtime-uniform `FAC⁰`. -/
theorem inFAC0_of_inFOUniformFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFAC0 f) : InFAC0 f := by
  obtain ⟨F, hAC, hU, hcomp⟩ := hf
  obtain ⟨S, hM⟩ := FOUniformSpec.exists_of_isFOUniform hU
  exact ⟨S.foToDlogFam false, S.foToDlogFam_isPureAC,
    S.foToDlogFam_isDlogtimeUniform false,
    foToDlogFam_computes false S hM hcomp (Or.inr hAC)⟩

/-- **Barrington–Immerman–Straubing (1990), backward direction for `FTC⁰`**: every
`FO(≤, +, ×, BIT)`-uniform `FTC⁰` function is Dlogtime-uniform `FTC⁰`. -/
theorem inFTC0_of_inFOUniformFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFTC0 f) : InFTC0 f := by
  obtain ⟨F, hU, hcomp⟩ := hf
  obtain ⟨S, hM⟩ := FOUniformSpec.exists_of_isFOUniform hU
  exact ⟨S.foToDlogFam true, S.foToDlogFam_isDlogtimeUniform true,
    foToDlogFam_computes true S hM hcomp (Or.inl rfl)⟩

/-- **Barrington–Immerman–Straubing (1990)** for `FAC⁰`: Dlogtime-uniform `FAC⁰` coincides with
`FO(≤, +, ×, BIT)`-uniform `FAC⁰`. -/
theorem inFAC0_iff_inFOUniformFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    InFAC0 f ↔ InFOUniformFAC0 f :=
  ⟨inFOUniformFAC0_of_inFAC0, inFAC0_of_inFOUniformFAC0⟩

/-- **Barrington–Immerman–Straubing (1990)** for `FTC⁰`: Dlogtime-uniform `FTC⁰` coincides with
`FO(≤, +, ×, BIT)`-uniform `FTC⁰`. -/
theorem inFTC0_iff_inFOUniformFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    InFTC0 f ↔ InFOUniformFTC0 f :=
  ⟨inFOUniformFTC0_of_inFTC0, inFTC0_of_inFOUniformFTC0⟩

end Papers.lipics_mfcs_2024_10
