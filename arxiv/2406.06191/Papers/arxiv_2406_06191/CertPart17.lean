module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 17 (`3458 ≤ b ≤ 3713`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`3458 ≤ b ≤ 3713`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_054 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3458 (packHex 0 [
                0x80000000000000,
                0x58fc9c2b8b78bde389c5cd616816980b4a00e0c239a33d3a,
                0xdaedac4d79802f8006338a08002c008cdc357cd171080001,
                0xb43040008dbf636eb408aab44084000e74dbc0b454e438be]))
              (.leaf 3459 (packHex 0 [
                0x20,
                0xe1e8148845e17b6fcc00066a2010007aa36a7b3e7a7dd96])))
            (.node
              (.leaf 3460 (packHex 0 [
                0x100000000000001353bad3fda,
                0x450f16086a3b85d05f403155a3820002aa446e8a2a7c55d6]))
              (.leaf 3461 0x3000d2b1a45093eb791f6)))
          (.node
            (.node
              (.leaf 3462 (packHex 0 [
                0x30000000000005987726aaf0d49fd604a,
                0xe697124163411672080402e422f9a82f56e22e6801300022,
                0x2850200033b18730bd495a320103000241fc3723fe7021f4]))
              (.leaf 3463 0x241a0872fbf0adf16))
            (.node
              (.leaf 3464 (packHex 0 [
                0x8000000000004a,
                0x478a48004d0da24f41ed5ae2dc3ca03a85c100e506c719fb,
                0xcb089ed733006400154e8c0800379a8ec7673fa496b80003,
                0xe03040002a462c0e4356b63b80840003f3a1499765f40eaa]))
              (.leaf 3465 (packHex 0 [
                0x8000000000100592bd6b2ab977c6bc,
                0x51ca79648c7460ad627920c000000000000001f5cd11e3a5,
                0x90e5fafad3c0a300301d8c080023d1e91206d73f4e080006,
                0xac4040003b4cf91e62e9aee4c08400063cdcf3dc5c781050])))))
        (.node
          (.node
            (.node
              (.leaf 3466 0xd50574c7aeaf879d2)
              (.leaf 3467 0x370ca8207c7bc8ce0))
            (.node
              (.leaf 3468 (packHex 0 [
                0x400000,
                0xbfa1cbe4661652bdcca8210a51e82d5c3944749040,
                0x33ec3b45d461d0bfa80002b620400022bfb072b61f77474]))
              (.leaf 3469 0x1000661ac4d740293bca2)))
          (.node
            (.node
              (.leaf 3470 (packHex 0 [
                0x200000,
                0x6d0bcfe1aaa7c7fe7926c709608cc03b8387020,
                0x659a9a3ee1e828fa80000b0182000368fe1753bb52a86c]))
              (.leaf 3471 (packHex 0 [
                0x60000000000000095a01fda0ae3df,
                0xd3137cb61140fb8062ae8e08007b42ebb03ccfd8d3a0000a,
                0xc4404003faae4b30bec5eb82408300047063cba31ff46c58])))
            (.node
              (.leaf 3472 (packHex 0 [
                0x30000000000141409b25a23a763dd6c4a,
                0x7b6b1f22ecc3c4b40904b609088d9719d82b9e5c01f4004e,
                0x34502000435662fbdcb97aa2c103001820695c71488612fa]))
              (.leaf 3473 (packHex 0 [
                0x100000000000000101d5db,
                0x2c87f4e07dc44b1028c00bfb030100103fcb4e605d9887c2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3474 (packHex 0 [
                0x20,
                0x1d3211865350a2488c0003b02010002c8827b15ffb83632]))
              (.leaf 3475 (packHex 0 [
                0x800000000000000f97b20355,
                0xfc665c7f5b5e83d03420121c438100048469e6854af7bcfa])))
            (.node
              (.leaf 3476 (packHex 0 [
                0x19933b,
                0x7082069d711a2e6012000318e28100020c83046caddbbef6]))
              (.leaf 3477 (packHex 0 [
                0x1800000000007c14e605ab552ec2d09,
                0x31c06c64bc7ad8bdcbe12240000000000000117c890a1c72,
                0xe4e1aad9bec0aa00337c0c18016e642768c7e2cdf5a80006,
                0xf840c0003dbee926685791a3c08c0002c085ab18ed7f9842]))))
          (.node
            (.node
              (.leaf 3478 (packHex 0 [
                0x200000,
                0x1d1b013bd42e8dfae4007714d1a024442770d48020,
                0x864c15f6c5f0979f80002401820022f23f5c7637161d06]))
              (.leaf 3479 (packHex 0 [
                0x140000,
                0x25b6b6cf30b0c5d8be986c4dc4d860304f9052020,
                0x8c873e46a628bfeeb07781060042ac181,
                0x8011b13411c62cb175cb0001be880c003636e44f32cca1d9,
                0x8206000177effb5e9551898808500031c28babdf21d8876])))
            (.node
              (.leaf 3480 (packHex 0 [
                0x140000000000e53818384f306a4f,
                0x5eb1dea9363f860387e52f922400000000000116faf08b6f,
                0x8457cc550e19a44004a203382c20400000000000000553c4,
                0x663a1779d696cf0468410390015012387000000000000000,
                0x1157da4ba8be4f37b85e3015e00448430601245fb11e55a2,
                0x8d809e0086000df82850004fd0f0901f1071dea00016c103,
                0x3f8a571c853375a90d000025061400003283353be6fd17,
                0x9020a0013fbba6abfd823a41408a00245d40b97c053e7106]))
              (.leaf 3481 0))))
        (.node
          (.node
            (.node
              (.leaf 3482 (packHex 0 [
                0xa00000000001225624,
                0x6ac55e9f678f5b3011fc30203f2fac9100000000000000,
                0x12622d8aa893777c062bade1040e400540a8e1804e32e639,
                0xab8aa18da6002180037e0a140054764bb8f74ae8fda80001,
                0x2830c005c1c55ac60fc9cfe2c08a0010184d321aaa046eda]))
              (.leaf 3483 (packHex 0 [
                0xa00000000000184139ebe0a6201125,
                0xd928f9226c302027cff9010000000000000001c6ccea8103,
                0xcfd2250e52c08300215b0c0c00da4aa37be7f5ff7be8000d,
                0xf84060018bf4da82218a341dc105001c48ffa05bf33bb380])))
            (.node
              (.leaf 3484 0x10005014662017b9a3a16)
              (.leaf 3485 (packHex 0 [
                0xc00000,
                0x9a2050ab5da0c494d8c56e84fb25e3d805f148490c0,
                0x79424a1a7bcc89a1b000037e20c0003352c2c77fb6d4cb6]))))
          (.node
            (.node
              (.leaf 3486 (packHex 0 [
                0x200000,
                0x60f204e10aae1c881358bb092086c03766c7020,
                0x3fd3b1809476d952040000aa1820009039020d5b81d87fa]))
              (.leaf 3487 (packHex 0 [
                0x80000000000ab4b3d0f56b4f,
                0xc8c0ada6106d90b19d22386c64810020194760700c8447c6])))
            (.node
              (.leaf 3488 (packHex 0 [
                0x40,
                0x6d89f31dc11173ee0800040020300090b490f52733b4516]))
              (.leaf 3489 0x507da49fdd9a2a64c))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3490 (packHex 0 [
                0x100000000001d3253cc17d1a2,
                0x4534806c659b94421c2378860482002e5af3016aba24790a]))
              (.leaf 3491 (packHex 0 [
                0x80000000000031103b886839,
                0x7057d0a5d97588d0a8e07ffee401000e0a5d5b3c65a75310])))
            (.node
              (.leaf 3492 (packHex 0 [
                0x400,
                0x3876b6703bfd8539b5850205fc01f7146020,
                0x133400898d0c349b56c00008018200029e46f5a16e523c1e]))
              (.leaf 3493 (packHex 0 [
                0x20,
                0x427139d67fca887b40007c820100069d5f974f30bf4692]))))
          (.node
            (.node
              (.leaf 3494 0xc62dda30f82133a3e)
              (.leaf 3495 (packHex 0 [
                0x8000000000020a3e3260fc157692c5,
                0x46f24963b857a86c276120c0000000000000004d9b33a1e1,
                0x49858e2730c0840021c28c0800499aefb6e0a9bf4b780005,
                0x44404007fc5f7a3dff175f19808400022a67e84e4f444462])))
            (.node
              (.leaf 3496 (packHex 0 [
                0x140000,
                0x67588486d90091f9c78f0c03c51066f0590b72020,
                0x41116c115771c1c788ade81140048f2181,
                0x8032a3c163ef12046b1a0001de080c00067aff2092813520,
                0xf820600278de3e7c0f07db77c085000233e2f6592dcad46c]))
              (.leaf 3497 (packHex 0 [
                0x200000,
                0x562a5854dd88cf1b353078d0d20df408073c7020,
                0x16071c62eed4ec90640001021820002d5b82c748fd7f18a])))))
        (.node
          (.node
            (.node
              (.leaf 3498 (packHex 0 [
                0x800000000000910d27358de00f85aa,
                0xd3cdfa3604cd856dcd100c000000000000000997ae754d0,
                0x3dbe8775aec077801ca38c08001dec5bb1c20b02c5e80004,
                0xb8404000902f4f194ed6df72c08400020d259eed90a4eed2]))
              (.leaf 3499 0x3e7a32afcd92ccb28))
            (.node
              (.leaf 3500 (packHex 0 [
                0x40,
                0x2806d97766d0e5010c0003de20300035402c55d596574dc]))
              (.leaf 3501 (packHex 0 [
                0x11dab6,
                0xfab506452ad01e00ea00232c2810002b56e7e79c3a7e59c]))))
          (.node
            (.node
              (.leaf 3502 (packHex 0 [
                0x200000,
                0x110509a60581c8157746a7873320030b040704c9020,
                0x5febd62bcc84b8f9c0002e02020002508d310bd3a7adfe]))
              (.leaf 3503 (packHex 0 [
                0x80000000000001,
                0xa60b4690aad21114e0830617c18780ce6e0e0c228646146,
                0x6c89c24a7a80328006da0a080048da7d3961ae2de5180001,
                0xd03040015ca006694a7e36ff80840002aca51eb9ed14b598])))
            (.node
              (.leaf 3504 (packHex 0 [
                0x80000000000000,
                0x283eef5bb6f3ef1a567c93a15014780998c8e0c16a5b874a,
                0xfe436f28b8002c00057c8a080015cb331a7c34cd68b80001,
                0x903040004fbbcd11d90fa588c0840005e775c74295156ef4]))
              (.leaf 3505 (packHex 0 [
                0x10000000000000005fe9d0,
                0xe013dfa4a5fd3302ca00defa301000a3b8fccdb5b4937ce]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3506 (packHex 0 [
                0x200000,
                0x8860c53f901555082266b9de31fc30303f51a89020,
                0x6017968e6d7d6795c80002d820200035d205347726b4934]))
              (.leaf 3507 (packHex 0 [
                0x30000000000001d099582da7dfc69afe3,
                0x50d10212b40d13388040289a8822756de9d24700110001c,
                0x34502000926e5aea228ccc204103000fbd943a1c308c949c])))
            (.node
              (.leaf 3508 (packHex 0 [
                0x40,
                0x1eb622e0dffc590e9400062a203000a8659bcacde11e632]))
              (.leaf 3509 (packHex 0 [
                0x200000,
                0xaf033d7abb3e1a5c80063d09e096004233c7020,
                0x1e6aef5662072ca38c0000ba182000c9b1aab8d3ae3b36e]))))
          (.node
            (.node
              (.leaf 3510 (packHex 0 [
                0x3000000000000cb0875e31009a82ab989,
                0xad1d1761f501edf9480413c920931848e2da93f801800032,
                0x4502000bf3d60ee96e7ad40c1030002ff060ce202da8c92]))
              (.leaf 3511 0xdafa7e8b8bf6ccd8e))
            (.node
              (.leaf 3512 (packHex 0 [
                0x48ae46c8f5601fb821c5002c8008c,
                0xd06020012e815b00f77d75f14102001006fe877c4cabeec2]))
              (.leaf 3513 0x4a080e5ca15e313be))))
        (.node
          (.node
            (.node
              (.leaf 3514 (packHex 0 [
                0x200000,
                0xe40725fb2f053d85a220c850ca0d5c0776b47020,
                0xba9d95d2234e204a40000fa1820004c72bcca2c68ad95e]))
              (.leaf 3515 (packHex 0 [
                0x80000000000026,
                0xad974268d30302dbde3aa9e28833402c34d100ec4a1bda0b,
                0x674fa4c75080580011408c08009d90605b36b3c0ba780003,
                0x5c304001b616dce2e56ab85ac08400072ccadc9e585ec84a])))
            (.node
              (.leaf 3516 (packHex 0 [
                0x1000000000000002ce7802bf0,
                0xc764bfabf6be84303b60166f03820002045028e38a19a47a]))
              (.leaf 3517 0x200076d338a1cf63f53b6)))
          (.node
            (.node
              (.leaf 3518 (packHex 0 [
                0x80000000000070c38edce556,
                0xd29dcd89b718a40d120b6c7c40100040a8a77e7f1e25ab2]))
              (.leaf 3519 (packHex 0 [
                0x3000000000028467de92406d8adf99a1e,
                0x78a329044e072d96490503f48051b3c9f9ec04d402880078,
                0x14602000b41c042975a8b5d4c10300228d0132d08bf87b06])))
            (.node
              (.leaf 3520 (packHex 0 [
                0x100000000000002,
                0xb90a216cc8a4e9b16e797ee1a01b800fb028e1821092a207,
                0x69dc159ac680370007ee8a14005e38be6d51df7f3a880002,
                0x30a0006ecebfd096f2b02540890003b545c745828093d2]))
              (.leaf 3521 0x9ade0975d9782a9ca))))))

/-- Kernel-checked Algorithm 1 certificate for `3458 ≤ b ≤ 3521`. -/
theorem certChunk_054_ok : ∃ node : CertNode, verifyNode node 3458 3521 = true :=
  ⟨certChunk_054, by decide⟩

private def certChunk_055 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3522 (packHex 0 [
                0x15bd20,
                0xd7bab8d885745201540041303010003831a5e55652be5ea]))
              (.leaf 3523 0x320ccd92841c71894))
            (.node
              (.leaf 3524 0x100039d1d727df43c276e)
              (.leaf 3525 (packHex 0 [
                0x80000000000000,
                0xebbce9bd85c1c40c635876e1c01e8812aa40e0ca1b33f8c4,
                0x9c1975357b803b8009090a080022e9e17cdfc722d0f80002,
                0x2c304002237b3ef3c71f2e654084001bd64e4ff14b148bb0]))))
          (.node
            (.node
              (.leaf 3526 (packHex 0 [
                0x800000000002673fce72d39da3f50d,
                0xb30f7da3dc5cc076cb0120c000000000000001ac652bee6a,
                0xeea15b2bf8c0898024350c08006004425f041a7014e00005,
                0x8440400084f3798298f68644408400443826fd01391a38f2]))
              (.leaf 3527 (packHex 0 [
                0x10000000000000025f234e,
                0x8016c6a2feced0702a800cdb83010002dddadc78bf5a830e])))
            (.node
              (.leaf 3528 (packHex 0 [
                0x80000000000007,
                0x67cd35e6c85b4e8153b75ea1d420a014d508e0c4171b0153,
                0xc46d8eb09f003e8009cf8a08005b0e664e9bc6073f180002,
                0x4c3040000cb1b55ca2199a3440840003220f690ea69a45c6]))
              (.leaf 3529 0x93ba8ea2adb9ad676))))
        (.node
          (.node
            (.node
              (.leaf 3530 (packHex 0 [
                0x600000000006bcb6a3a3ca2af5c0e1d6c,
                0x7edf2583ca45cdf3c9085b68a178bfa98cf1fe4c02540068,
                0x345060033f28e2104245abe90106001135d572b25783ac7a]))
              (.leaf 3531 (packHex 0 [
                0xa00000000000055866c050260115b6,
                0x32585ba20024e81994b10100000000000000019ddb66af51,
                0xc7724ecd2ec06a0017678c0c00b30526842d65e417d8000a,
                0xb4406001a02253d098e1a37fc105000371504c304c4ac21a])))
            (.node
              (.leaf 3532 0x13670f9be8840e5db6)
              (.leaf 3533 (packHex 0 [
                0x3000000000005c777ebd90a88,
                0xe94e18d7a428df140017387a4060004252920b24d34d636]))))
          (.node
            (.node
              (.leaf 3534 (packHex 0 [
                0x4000000000000000d2ef9180c8c5d40a18a3e04980142,
                0xc46020003cffd0341fa06cccc10200023834ad79cd75e926]))
              (.leaf 3535 (packHex 0 [
                0x100619,
                0xfbc26b0f153f3b80098001136281000439b27b0dcf0be0e8])))
            (.node
              (.leaf 3536 (packHex 0 [
                0x600000000009d70700,
                0xab0d97f415792ae8ebb2463a3056b33890a0000000000000,
                0x5bb77ca201bda96080e6d8e16c16f80b9ca0e10ec9f15a8e,
                0x2462fe86018048800c710a0c00342f744779de6aca480006,
                0xa8406002c895db0a2e69e64241060005bbc05ada248be992]))
              (.leaf 3537 0x4cce5bcf1ddf3d03e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3538 (packHex 0 [
                0x200b6b,
                0x525a59fd94a015a009400104c2830003e229d3f37c99cd1e]))
              (.leaf 3539 0x2823c1c5fdcd6bd12))
            (.node
              (.leaf 3540 (packHex 0 [
                0x20000000000000ba25af7cc,
                0x9b9fc053646697448857904404c203800000000000005cd8,
                0xdc9cf80b1ffd9a833f84203aa015f3a386552d25c2e77dd7,
                0xd3ac26013a0038ac305002c878a8d336adc50ca000492102,
                0x800aebbc2d923ac8671500005e061400644b754df1e1e6ef,
                0x1820a000bf0a869cd9815cd8c08800053ed1086d7c06e11a]))
              (.leaf 3541 0x1000614c884b2cf86d9bc)))
          (.node
            (.node
              (.leaf 3542 (packHex 0 [
                0x140000,
                0x4e420b64b7fa59555fa5c3d5c5606fb0660462020,
                0x3cb75bf6490357b1579a7812700514b181,
                0x8024912da2bad5ea13f4000206080c0034cf273bd990b393,
                0x20206000cac8244e4beaa8c50085004aaae67f6555d463d6]))
              (.leaf 3543 (packHex 0 [
                0x1e4dbd,
                0x46ec468be46c22601aa005e92301001c60772f49147aeaa6])))
            (.node
              (.leaf 3544 0x2e396ee522efec0de)
              (.leaf 3545 (packHex 0 [
                0x40,
                0x16b744593ff49bb9540004a820300027e74811a377424ea])))))
        (.node
          (.node
            (.node
              (.leaf 3546 (packHex 0 [
                0x800000000000004d88f0926c,
                0x2f577f862001861063e0356e0381000cc6fbcefc06248f0c]))
              (.leaf 3547 0x264986a5f6b8940a2))
            (.node
              (.leaf 3548 (packHex 0 [
                0x40,
                0x1cf1e4d4738c9b46e9400099620300067ffec284e943452e]))
              (.leaf 3549 (packHex 0 [
                0x321aa3,
                0xcd82485f646cc1e013e0039f830400032090f6c273eda0e4]))))
          (.node
            (.node
              (.leaf 3550 (packHex 0 [
                0x5af7b9bdb673b74fdbde4030c00a3,
                0x98602001a6410536d2963c8201020002947f0fccbc75c8c6]))
              (.leaf 3551 (packHex 0 [
                0x8000000000000037679d067c,
                0xee3b31d04fb784c047a01eb103810004c62a9a7142aa8cba])))
            (.node
              (.leaf 3552 (packHex 0 [
                0x100000000000034e78d9f3358243377,
                0x627f5822ec3eb83de7e1018000000000000000492b273d19,
                0x35520b718c0668016338c1000909a9b0d4979032f900003,
                0xf8308000954305e92ccb5846c08800031767b247d72d2d62]))
              (.leaf 3553 (packHex 0 [
                0x800000000000046ea29b65a7,
                0x97035db45976877085205620c4010002f43ce3448a8a471a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3554 (packHex 0 [
                0x60000000000005a2a44bd4a816d9ec8c2,
                0x45b712e173812c4b48080663c1bf6932ae32568c01380023,
                0xdc506009bfe85a2384cd74a141060065354ac6f41137ae6e]))
              (.leaf 3555 (packHex 0 [
                0x800000000000c1,
                0x423368d698f2530fa1370ae3244598499a9900f6a92732a1,
                0x261a5b64ce806f0019470c0800422c0ec2bc8d63d2000004,
                0x543040006b7161d1dfa215264084000472e84880c98ae910])))
            (.node
              (.leaf 3556 (packHex 0 [
                0x8000000000002519e9dcd1a2,
                0x7a22c49884bb8a50d380ba38c40100192aa814350cf2c400]))
              (.leaf 3557 0x200031ec32c34ad567f6e)))
          (.node
            (.node
              (.leaf 3558 (packHex 0 [
                0x10000000000000004602a1,
                0xe4811c42ec9b3270244009da0301000b93ced1494437af7a]))
              (.leaf 3559 0x58ea3da710d108bde))
            (.node
              (.leaf 3560 (packHex 0 [
                0x10000000000011d4d4c9159de241f276df180e39c54,
                0x1864ede901c0000000000001698bea4fa23759929b407b43,
                0x1833e01c6db1c30000000000000002cea66c1ea6f87c7676,
                0x9810000400f1828680f976fa096442ed4b004f000905142,
                0x1301f736f77bcae8e70000a2881000196d387e6c96266e,
                0xc820a02b6e09ba920877d5c74088000c0571f623852354ee]))
              (.leaf 3561 0x34cacfb3a563bbe2a))))
        (.node
          (.node
            (.node
              (.leaf 3562 (packHex 0 [
                0x100000000000015d8a400db6b,
                0x41bee639383a88409b006f14640200071ce01860995d3052]))
              (.leaf 3563 (packHex 0 [
                0x3000000000000725668021d538c07905b,
                0x48a71501af4180bec80401aaf61c4d7b8175b9640158002a,
                0x50502001b1a38341d5883a3c810300025cef66038d94ecd4])))
            (.node
              (.leaf 3564 (packHex 0 [
                0x8000000000000003f2f8ec490e68c276ddf3e0488013c,
                0xa06060293e484774ea2bf7f1c1050014a8e48f20fb997edc]))
              (.leaf 3565 0x2000498ce5ed390032c34)))
          (.node
            (.node
              (.leaf 3566 0x596260c7b62ccb722)
              (.leaf 3567 (packHex 0 [
                0x300000000000030f0415ec0e500e668f6,
                0x69f9142197c15e924804014b1a2ce870a497c758014c0027,
                0xc4502004af8e76be2975d8af410300020d3407cde1afe53a])))
            (.node
              (.leaf 3568 (packHex 0 [
                0xc00000000000000069fd6f5209,
                0x6496b0c08dc0a78032238c080045c119539d8df3dcf80006,
                0xd84040107ea314187a1d22cbc0830005718bd45053d688cc]))
              (.leaf 3569 (packHex 0 [
                0x4000000000000000c5693d0a99c7f122d853e051c0182,
                0x5c60200025c45ea65b4ffb09810200023f43581d3c8a17d6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3570 (packHex 0 [
                0x1c000000000001aad48f0703606ca0585ecac44284dc0,
                0x37c822030000000000000009368474081237bdf236c3816a,
                0x722618282904f632856f55158970069000e99142000ed2,
                0x318ca372da29410000ee881004164618a60d47de8f200000,
                0xf43080003f0c949a977987a1c0870003b0e76fda3c9d1508]))
              (.leaf 3571 0xc0aee4d8736b5df2cc))
            (.node
              (.leaf 3572 (packHex 0 [
                0x200000,
                0x4a6ce824497102055f51c3e5b1a8254c2953a48020,
                0x111ec31ac928d9fd0c00024c18200049b15059e42b05f9e]))
              (.leaf 3573 0x200023b7d2c3d25e307d6)))
          (.node
            (.node
              (.leaf 3574 (packHex 0 [
                0x800000000000928030c861b4,
                0x89e9efaaeb028960b7a0933604010006b1606520cf83f5c2]))
              (.leaf 3575 (packHex 0 [
                0x500000000002aee5fd,
                0xc2188bb557b388be44d1f62f643d9acc9080000000000000,
                0x1329bdc7b27a736d85e0ee21000e18052480e0c0201346cd,
                0x37486e96a3802180036f0a0c01a5caabe1c9960436080001,
                0x2430400121b539d9a2625e880085000494bf7c56998066e8])))
            (.node
              (.leaf 3576 (packHex 0 [
                0xe000000000002216fa4fe9298ceaa9f5511da29835302f0,
                0x5f901800000000000002959e4292fc003157c381cc2101d9,
                0xb29b1c2931bcc7f37550fb24ac50083001533142005a3d,
                0x19e502cd73217c0001420810004abe302181d3f364680001,
                0x303080023963071106ece7e5c0870002bc0369af0c44861a]))
              (.leaf 3577 0x2cd6e31e2ef6ce852))))
        (.node
          (.node
            (.node
              (.leaf 3578 0x100098f8aeddfcdbbbf5e)
              (.leaf 3579 (packHex 0 [
                0x40000000000000013c3dd3b59cbdf1c6744e604a8014a,
                0xa86020014c73c083428c162041020002627a8cc45be08ce6])))
            (.node
              (.leaf 3580 (packHex 0 [
                0xe00000000000328,
                0x3b2f9e13683dec8e15e65632044b04809690180000000000,
                0x43eb8f12c14f5a04c48cdfc27024e01016e1c28000000,
                0x9986f0862da16eef72de809e001cbf1820011f5,
                0xc07ce51252fc1900019a881000974dde13387237d1280001,
                0x6c30800400a6985dbd2a7098808700054519a46abd7564d8]))
              (.leaf 3581 0x2000e14bafe2d87ce9dfa)))
          (.node
            (.node
              (.leaf 3582 (packHex 0 [
                0x600000000000003a01300a742c153,
                0xb84595de15414e809efb8e0800c7cbaa8de0be3ae630000e,
                0xc84040004ebbf1458d7f398bc0830010738c05137f7e3aca]))
              (.leaf 3583 0x5ea129440997df3b0))
            (.node
              (.leaf 3584 (packHex 0 [
                0xc00000000000024685b20ad530b40,
                0x5a59ca7217818180c94e0e1001a4d38a5c12e1cb88780011,
                0x4c408003e2f383c8c05ed243c0870003df81a6f963635116]))
              (.leaf 3585 (packHex 0 [
                0xe00000000006930,
                0x28825152d06e4c199b553642866d88d26a12180000000000,
                0x249ed38168d768821605882432034101ca301c28000000,
                0x109cc1fb338b725875bd980d3002e7a182002887,
                0x3973a10c07f8ee00025b881004a8a6107f366584baa00001,
                0xe83080023766778e83e83cde810700057a5fd381d73ea02e])))))))

/-- Kernel-checked Algorithm 1 certificate for `3522 ≤ b ≤ 3585`. -/
theorem certChunk_055_ok : ∃ node : CertNode, verifyNode node 3522 3585 = true :=
  ⟨certChunk_055, by decide⟩

private def certChunk_056 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3586 0x3ef33d7e882363725a)
              (.leaf 3587 (packHex 0 [
                0x4000000000000000f8ae48e8c0cc377e1bc2e041c010c,
                0xe86020019eb5c29ad0a109e541020002557e8268c41145f6])))
            (.node
              (.leaf 3588 (packHex 0 [
                0x700,
                0x23e3e810903d7d587c13bda744b29a465476e3749,
                0xc0000000000003d620b2c88f0e8443b537d5e1e42210166,
                0x359017558803f996ce86f113880840021ba0c1002ec414ef,
                0x304bd8fe26802000032c8a0c004d9c02f17b1597a2280002,
                0x6430800fa713a38d94748b2481070122199a3033da224556]))
              (.leaf 3589 0x20024b76d73055492a21c)))
          (.node
            (.node
              (.leaf 3590 (packHex 0 [
                0xc0000000000030b,
                0x12c57140b5833f6987b64a2342a682040f90140000000000,
                0x5adfd37a104d22f3f8870c09e802db88c101120417a3,
                0x94e776c2c3802500040c8a0c00b7915c3ddb009ec2900002,
                0xdc30600111061f9699fbe2b18106005afd54f41cf87b430a]))
              (.leaf 3591 (packHex 0 [
                0x80000000000015,
                0x3d24e1c946cd75eb11378be26c302027d42900df6347211a,
                0x35fed136078054000ff10c080007e39d85c48948e3600003,
                0x3030400093d7f10c3da81bd3c08400026bf2af176868570e])))
            (.node
              (.leaf 3592 (packHex 0 [
                0xc00000000000c6a,
                0x3f890b1a687a16c320ef922ac3770326b810140000000000,
                0x2f6a463389416cf82a99ddc0c60042578c100a1974cf8,
                0x69bd0f1a96002c0005748a0c019e82b8f5b44b876a580003,
                0x943060010b350eda5a70fc21c106000377da21e45978d222]))
              (.leaf 3593 0x10006163ba379fb4a5604))))
        (.node
          (.node
            (.node
              (.leaf 3594 (packHex 0 [
                0x60000000000091705a,
                0x87319bcc6c916094de31b6272c2cd6ac80a0000000000000,
                0xb8928ba272f9cfad991102120108006b328e101318fcc59,
                0xb6fa807ac280378008020a0c0091993c5320780165180004,
                0xc84060174e3157ec5a0f66b10106000518fc54bd24e06b62]))
              (.leaf 3595 (packHex 0 [
                0x6000000000010e872a,
                0xab9e13e0796a6ee658320030c440952090a0000000000000,
                0x309a1e5628425b7b87380ae14813d00914a0e104453e7ff0,
                0xb2acb2b6698040800a368a0c005b6f6aac07563dcb500005,
                0xbc4060008a3ac729dce969580106004c32ed1da506351866])))
            (.node
              (.leaf 3596 (packHex 0 [
                0x140000000000000,
                0xd3c583ac0e19b6e30c627f618018c80d2c78e21b61e8f705,
                0x6ae436fdde004d000dc10a180028c1a0b15387e042c80007,
                0x2c40e00c8307741b41569a78c10b0003275c603bee98528c]))
              (.leaf 3597 (packHex 0 [
                0xa0000000000004dcdff21a695e16a4,
                0x97d768e1d82108154850e1000000000000000093ed5d426b,
                0x503c3236fcc0610014300c0c0112548afd4c041f39180009,
                0x90406000b338904b5d4e1bd44105000974a1e7c5a40f1f80]))))
          (.node
            (.node
              (.leaf 3598 (packHex 0 [
                0x140000,
                0x4d460cef365f3a2a2632933ac4f0632053adf2020,
                0x67964ffde7f44c97e040a810c004557181,
                0x800a969f3bc0ceb84efe0001cb880c0044bda47ae0015296,
                0x582060003556661ecafc4474c08500097729fc482d44c03e]))
              (.leaf 3599 (packHex 0 [
                0x1400000000004f969b2b882e402b,
                0x79961b02ca410633084db912240000000000013a3ba51a0b,
                0xb08ac651a1dcec4184c2035df5204000000000000003c829,
                0x513e3b06f7d910d5b84203a6015d82387000000000000000,
                0x27461ac302f0779b4dc2301660046dc306040bca82223ef2,
                0x4e77700088000e5c285002fe9cbedab2ce81c02000174102,
                0x801cf7c3fc54789b38bc0000258614000e173f434b7d1d76,
                0x6820a00143e24c6fa0ab96eb408a000333d050f3ce680498])))
            (.node
              (.leaf 3600 0)
              (.leaf 3601 (packHex 0 [
                0xa000000000032f02fd,
                0x7c8916516ab59c8ca8f208319c4274149100000000000000,
                0x1bda7f675880b061cc06d861080e98057670e18155d2b42b,
                0x97dcad070700220003978a14004b9989cd2bcd63db500001,
                0x2c30a000aae05b1e7b9522b8c08a00034c668e761e0e592c]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3602 (packHex 0 [
                0xa000000000004758bdf320eb0d6668,
                0xdda172e278319829dee9010000000000000002c4b709d706,
                0xa795dc58240860022b08c0c016a8539bbd233d85c08000e,
                0x5c4040002c81cb16ef6d0f9f410500022e0d216472b43884]))
              (.leaf 3603 (packHex 0 [
                0xa0000000000005,
                0xe929606b05f9ff88565f12e1d82110154e60e11ae08b6f07,
                0x61ecf59d8d80610014348c0c000ea42a4a9990ac9ca80009,
                0x94406003b6242676a2eb08f981050004d7dc5755393cac10])))
            (.node
              (.leaf 3604 (packHex 0 [
                0xc000000000016a2a20,
                0x24cc38bfde48b8643eb26e3fd0651ee49140000000000002,
                0x6122eb407383fe92567071a18018d00d3178e211d74bdfb8,
                0x91a518141b004d000dc50a180011b250b7c3b34881f80007,
                0x2c40c00667bed6e9129d70b1410c0005a9f9d22a91fc9496]))
              (.leaf 3605 (packHex 0 [
                0x6000000000017818ea,
                0x7a3f7d21d8a6881672720230d440bb7090a0000000000000,
                0x79aa6f95085b577c50cec5e14813d80918f0e1071cfb07b6,
                0xbde8e7d0178040800a3a0a0c033f08a81c70bbf96e900005,
                0xbc406000fa56d132bb85457d0106000c275db64c040a6828]))))
          (.node
            (.node
              (.leaf 3606 (packHex 0 [
                0x60000000000062f669,
                0xd1934b1b2a871cecea31b8273c2cf69880a0000000000000,
                0xf4835e9cfddc74f087cb42120108806b6f8e100c4616d51,
                0x7fd4a4b76480378008058a0c00ea437005945e7ef0280004,
                0xc840600bffb02af1f7ac2ced0106000a2eee9f5c408616d6]))
              (.leaf 3607 0x21bcbc131b24ad196))
            (.node
              (.leaf 3608 (packHex 0 [
                0xc000000000000b3,
                0xf9b82cfa8d7fca139569822b03790329b690140000000000,
                0x1a971fd2929420bd45e9d740c680428a0c101cec5ad08,
                0x98d974a5e3802c0005778a0c0039c964c9366b15adc00003,
                0x983060003f4b442d6abffa01c106001431cb4d6d8e83770a]))
              (.leaf 3609 (packHex 0 [
                0x300000000000046fcc8f7a9a0cbeb5156,
                0xb21f136182013ff5c804027f518e5d045a1c9c8801400025,
                0x64502000ed70d596db08367d4103009a1ec782d3f72c2d90])))))
        (.node
          (.node
            (.node
              (.leaf 3610 (packHex 0 [
                0xc00000000000234,
                0x7fa00d857356c80406a8562382a882067490140000000000,
                0x74935687f73a1990ea678c09e802de38c1006dfbef84,
                0xd9c1f95b95002500040f8a0c005a7799a676f11d1a800002,
                0xe030600233168c820b19a5cc4106001f107e4aa0f6526e42]))
              (.leaf 3611 (packHex 0 [
                0x20,
                0x1a85f394ffcf74abb40007982010009f77535d678f08674])))
            (.node
              (.leaf 3612 (packHex 0 [
                0xc0000000000003d,
                0x32b82e2b6f63bea509c6661e422301683490140000000000,
                0x19ab3e0bca75bec4ff47ac0840021e08c1001eb98faf,
                0x4057fcc8cd802000032f8a100a561a536460fbd7c0180002,
                0x643060018832068f54dd1313c10600025efd06f3cb36891e]))
              (.leaf 3613 0x1000ea29ad23fadf19562)))
          (.node
            (.node
              (.leaf 3614 (packHex 0 [
                0x10c27e,
                0xfa1e929195ee9a0013000363e281023923840d54fb0b5780]))
              (.leaf 3615 (packHex 0 [
                0xe00000000000a5288210ffc64d21bbb2157ae42c67608e5,
                0x501218000000000000800d86ed570b955a9243647c320345,
                0x1cd611c2f87d88b1d051102e1efa00d4002ebc182001450,
                0x4e61ee630be31000025e0810007e1b4e63807eca18080001,
                0xe8308006f0d4679eb1016b9cc107000296a2a3dbf5700d52])))
            (.node
              (.leaf 3616 (packHex 0 [
                0xc0000000000000b95b88cfbeb39f9,
                0x68895cfe17c18380cacd8e1004d42dbbd1b0f19eff680011,
                0x60408003d6b094ac092a924980870002697db4abc4a6ad66]))
              (.leaf 3617 0x100523319305ab2ee5cae))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3618 (packHex 0 [
                0x200000,
                0x1da2848e79913f35d60fd770aa0a840502807020,
                0xed379ee6e04bcc2940000cc1820002d4d546e6c3e97314]))
              (.leaf 3619 (packHex 0 [
                0x101f13,
                0xbe90cdb2ef915c400b40016b6281000babadba27c6992144])))
            (.node
              (.leaf 3620 (packHex 0 [
                0xe00000000000bc51a29c59a20d2bab764e586324452848d,
                0x77901800000000000003b0d98fdb242bf9cfe5ea2c270251,
                0x103d31c2a00a8ccb191302a195d1009f001cf6142000e3d,
                0x25926830aaf03b00019d08100194aec28a59c7ab35480001,
                0x70308001ba5e63de10dbf75cc08700043c9d56c9b3f8ee5c]))
              (.leaf 3621 (packHex 0 [
                0x180000000000007b0a318f8cb,
                0x7cd4d84b977f8600632034ab6383000a0af208c183575002]))))
          (.node
            (.node
              (.leaf 3622 0x3040137e6813e977e)
              (.leaf 3623 0x29d304a72cd599152))
            (.node
              (.leaf 3624 (packHex 0 [
                0xe00000000000240365429ba1eb625ba2f7d3e29c35982fa,
                0x79101800000000000001ec105373f8a599b5e3494c2181dd,
                0xb49a1c28fa5d4eaba892d06c2bc0084001563142000df3,
                0x6126c6117f0f94000144081000490dd5f17432f96db00001,
                0x30308004d945ed10df856ed3c0870009ad36ac330b459c3e]))
              (.leaf 3625 (packHex 0 [
                0x20ec14,
                0xfe50f0051faf99800fe0027f82830012e8eb5240d0142206])))))
        (.node
          (.node
            (.node
              (.leaf 3626 (packHex 0 [
                0x20,
                0x6dff068fd24dbabd9400075e20100022fceaf75989c2cee]))
              (.leaf 3627 (packHex 0 [
                0x300000000000011f47cc257965d8da651,
                0x241d0ea10540a6e48704011552ebc5a20e2d0fdc00f80018,
                0x38502000074442226264311781030230d4778229b2c1ed4a])))
            (.node
              (.leaf 3628 0x100025cb027bed301b6ea)
              (.leaf 3629 (packHex 0 [
                0x513414ebe36af1ee1137c02f8009c,
                0xd86020008d7a28343763011e4102000342f87b5760c77432]))))
          (.node
            (.node
              (.leaf 3630 (packHex 0 [
                0x1c00000000000199d525031723b07246a94dfc4304e80,
                0x38b822030000000000000039d66e328ec3279f26fbc7816d,
                0x73be18282c77feff6dddfd9fe1d006a000ec3142000764,
                0x1765a43e777e270000f088100032409bc25f0dd523a80000,
                0xf430800208405f04d23cc6eb008700032f9372efa2f7311e]))
              (.leaf 3631 0x4cfe006f6304960f4))
            (.node
              (.leaf 3632 (packHex 0 [
                0xc0000000000000022c7c92c9a8,
                0xe94f2f257fc0a90032e30c0800863d60912ce6d53e080006,
                0xe840400c752c5ea7c3683b4bc0830002a2051f6e32f3c068]))
              (.leaf 3633 (packHex 0 [
                0x20,
                0x1a3028a40597be62540006362010002b5fbaa4980d17ada]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3634 (packHex 0 [
                0x100000000000000021f5ed,
                0xdd9d70fa41d30dd01d800706e30100033ac1f44128797b48]))
              (.leaf 3635 (packHex 0 [
                0x102b37,
                0xb099ee2f54ab25400a000126c281001746cd1369ff0c5348])))
            (.node
              (.leaf 3636 (packHex 0 [
                0x80000000000626813120edcaf8baca,
                0x38d13d241c650889017120c0000000000000040928ee9eb3,
                0x58ef0efa0409280283e8c0800124ff92cf098702a780005,
                0xe8404000aa2f2350417d940240840015479cdc737d7c2a3c]))
              (.leaf 3637 0x10014c7e2271878f777d6)))
          (.node
            (.node
              (.leaf 3638 (packHex 0 [
                0x3000000000000a5617a6907f539e140e6,
                0xaab5138187414708880405869fc52ace7a5d44ec01440025,
                0xec5020000140c1f04a2f3adfc10300035650a8df751f0ade]))
              (.leaf 3639 (packHex 0 [
                0x100000000000000020524d,
                0x483c24722af3777026600ad68301000c013ad78f7d7c738e])))
            (.node
              (.leaf 3640 (packHex 0 [
                0x100000000000172c1eedc4cd0f76a8650e0d423a455,
                0x6867948901c0000000000003f7ce5f9e7a247ccc1969a243,
                0x2034901d1131c30000000000000000c5ba389956db21d139,
                0x2c8103004141182823633c5ced1ea0d3db5004f000928142,
                0x305e3564d9fdca82f0000a4081000b03b432b94f868ad,
                0x2080015768c955b4f4e6cf80880002418453dfafa2f270]))
              (.leaf 3641 0x316b9b64788d9f552))))
        (.node
          (.node
            (.node
              (.leaf 3642 (packHex 0 [
                0x10833d,
                0xa6243f3b6b8bd9200b40016cc2810003a5bcc45efd75f76c]))
              (.leaf 3643 0x3ad08fab802ea3cdc))
            (.node
              (.leaf 3644 0x100165852d365efb843fa)
              (.leaf 3645 (packHex 0 [
                0x400000000000000032488966a225e508d9c2e038400ce,
                0x7860200058526c243cbefd93c10200023de8da5503946444]))))
          (.node
            (.node
              (.leaf 3646 0x248fcd3f976b5667a)
              (.leaf 3647 (packHex 0 [
                0x200000,
                0x70dc7c5442c0411274e4006b0f010d40af6e07020,
                0x19253d5ce2b9651ae800012e1820004fa0badded35d5852])))
            (.node
              (.leaf 3648 (packHex 0 [
                0x10000000000015748196bb0d82ac2cc,
                0x7bd788e2f83fe83fdcb1018000000000000000bd91d87868,
                0x98c303f3a2c0680016b30c100040aacb8915f66a29680004,
                0x8308001ca3b494af884c595c088000209c595e4ed91a4b6]))
              (.leaf 3649 0x117bd46064e0922b88))))))

/-- Kernel-checked Algorithm 1 certificate for `3586 ≤ b ≤ 3649`. -/
theorem certChunk_056_ok : ∃ node : CertNode, verifyNode node 3586 3649 = true :=
  ⟨certChunk_056, by decide⟩

private def certChunk_057 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3650 (packHex 0 [
                0x800000000000588d960ab3b9c50c5c,
                0x96ba7b62d43be0394fd900c0000000000000007248b360f4,
                0xf5dd5f90c540630014ee0c0801960ea3a4d89c9297580003,
                0xd0304000b5834db3e9e427c7408400049bf9ed1854401474]))
              (.leaf 3651 (packHex 0 [
                0x800000000000001c302a8854,
                0xbaee9a05a48b83f037a0141e238100068a4066602ef50c84])))
            (.node
              (.leaf 3652 (packHex 0 [
                0x1000000000000000105346,
                0x4a581fe81b5288b01ba0064923010002dfb784db20b941ee]))
              (.leaf 3653 (packHex 0 [
                0x30000000000003a1e37cd8e0a,
                0xa02775175d4b8930b3c08e08e40600351a1b4eb3e53ba9a2]))))
          (.node
            (.node
              (.leaf 3654 (packHex 0 [
                0x400,
                0x20b179f5322523f505fd5605d401e16c6020,
                0x3a8fa428b30911044400007c1820002acc1aa25daf18136]))
              (.leaf 3655 (packHex 0 [
                0x10029f,
                0xcc170c6d9ae33b6007a000bb82810002d64d270cf88da8fc])))
            (.node
              (.leaf 3656 (packHex 0 [
                0x800,
                0x115549eb698b9ce01182caa05f401f1f46040,
                0x44af69f85b3ec529c00007e185000269d2e199997145d6]))
              (.leaf 3657 (packHex 0 [
                0x20,
                0xb2cca7274c80e803f40008fa2010004978866b532f8af4e])))))
        (.node
          (.node
            (.node
              (.leaf 3658 (packHex 0 [
                0x1000000000000000c4a17b,
                0xf51943db922671902aa00ce8e30100075e38103a154b5322]))
              (.leaf 3659 0xff321967bb0eab062))
            (.node
              (.leaf 3660 (packHex 0 [
                0x20000000000001ce83afa4bd4699fa8f5448bc4,
                0x9859a046b74203800000000000002ba25d4b59fc7294c9f4,
                0x4584303bc016b2038600000000000000012d0173cc081db4,
                0x1e145d013e003a44305003fa3f7b0a65fb7edc60004ac102,
                0x803afc854b932e8c704800006006140067db5e85ce185d7f,
                0x820a00126059936b5a929bd40880005a752f0bbbe860f98]))
              (.leaf 3661 0x100075490ad1b963d9d78)))
          (.node
            (.node
              (.leaf 3662 (packHex 0 [
                0x1bb1cc,
                0x859f06e56baf63a01b80063e63010010571f9f5753406112]))
              (.leaf 3663 (packHex 0 [
                0xa000000000000556a5bd7dc988a0af,
                0xae8b3ae1fc24a0194031010000000000000000421d61328d,
                0xa943faa764c0690017220c0c00fd9794f32376707b08000a,
                0x9840600213082454457275dac10500037df76845a3fddd06])))
            (.node
              (.leaf 3664 (packHex 0 [
                0x4654d84c1bdb10c5a0834024c0066,
                0x8450200094f07a78a9784897c10200027cc26b8a26d4ebac]))
              (.leaf 3665 0x10002857a3cc2b66184d2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3666 (packHex 0 [
                0x4000000000000001fae4f43b7207d72e3b5ae04700131,
                0x746020017d11e3a7356637e0410200039e6d0e7b050a9a0c]))
              (.leaf 3667 (packHex 0 [
                0x60000000000000eaa3597044ad15a,
                0xe007c35e1481400093bb0e08009636add098bfb03868000e,
                0xc404001afc97c919dcd7868c08300114a9abd32f0c50db8])))
            (.node
              (.leaf 3668 (packHex 0 [
                0x200000,
                0x104f0909b65e33bdee99a2270ee10b40ad6b47020,
                0x15bcad2421b50c94c800012c1820002611f115884025b8c]))
              (.leaf 3669 0x10004c88338f490132b70)))
          (.node
            (.node
              (.leaf 3670 (packHex 0 [
                0x200000,
                0x869e7d574da3033c35dd6d084075002bd3c7020,
                0x17c26eabeebae8f36c000096182000750551a412bb91dfa]))
              (.leaf 3671 (packHex 0 [
                0x8000000000000014efa68559,
                0x918273afdc39848042a01b2d03810004919e6ba1e710b76a])))
            (.node
              (.leaf 3672 (packHex 0 [
                0x300000000000c0c3fec74caa1d9a8fe06,
                0x2a6120030844009209046b5cf3023b32129ac5b002000051,
                0x24502000fc932cf4aa83618f4103000cd14aa0067370d2e4]))
              (.leaf 3673 0x380dae5fd0bee1c54))))
        (.node
          (.node
            (.node
              (.leaf 3674 (packHex 0 [
                0x100d7d,
                0xfbdb9c5a022009e008c000f1628100024938d8d4de3220dc]))
              (.leaf 3675 (packHex 0 [
                0x3000000000005d07a9ec43bfdd2c41e46,
                0x33e31e62d1c38b7789042f928426f71127db92b001e8004a,
                0xd8502000e7241eee558ccef84103000471b52fde3935793a])))
            (.node
              (.leaf 3676 0x3e32af7cfd7774caa)
              (.leaf 3677 0x30004c1457cc18914422a)))
          (.node
            (.node
              (.leaf 3678 (packHex 0 [
                0x20,
                0x290ae77ad09072c8bc000924201000fb99f4e186feecf5e]))
              (.leaf 3679 (packHex 0 [
                0x140000,
                0x181e9cd50fee860b479b1a80dc6508c1094cd92020,
                0x53a330ce8f095459332198161006dd1181,
                0x8034795e8791c9c18e3f000288080800119b8cfcdb74babb,
                0xa8206000b355c856794b240a808500163683ae6c92df1152])))
            (.node
              (.leaf 3680 (packHex 0 [
                0x100000000000001,
                0x2ac771f66c3c3d260d79cfe1a81c601085f0e18563d91d76,
                0x22e1f54057003880083b0a14029bd9d1308a5b96e2680002,
                0xc30a000c6797852071893508089000e545c9b3ea63956fa]))
              (.leaf 3681 0x406bf25af38a5fc752))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3682 (packHex 0 [
                0x140000,
                0x494762da5b6008773aa1c9f27c60082208395c2020,
                0x86e99f27027cfa70d14f40814d006386181,
                0x80389f722ccfc871ee3600025a080c0064436005cea45a25,
                0x40206000a3fe1cc888fa56e7c0850002c35ca466dac2d4e2]))
              (.leaf 3683 (packHex 0 [
                0x20,
                0xaa55d1a327ec7ba66400094e2010013687ba77531861776])))
            (.node
              (.leaf 3684 (packHex 0 [
                0x10000000000000003fd527,
                0xe48204993e3ca47026000aa7630100026c58381fbb1ca12a]))
              (.leaf 3685 (packHex 0 [
                0x3000000000000003b39dd5,
                0x69183760d1c5a2302ee00f2ba3030003da26c41ca7a9e052]))))
          (.node
            (.node
              (.leaf 3686 (packHex 0 [
                0x1a0c63,
                0xafa4530a293918a01b000607a3010013cf709658d98fd8b0]))
              (.leaf 3687 (packHex 0 [
                0x4000000000000001f53728af5bf2bb35bfec604f0016d,
                0x346020013a0e18037d5f7a2d41020039c10ba63740d22842])))
            (.node
              (.leaf 3688 (packHex 0 [
                0x1000000000000018c181809d5,
                0x523a7d56d59886206600373bc38200039a4b598ff56d510e]))
              (.leaf 3689 (packHex 0 [
                0x113cb2,
                0xaa08a0618fae90201020028dc281000c7e209049b08e5af2])))))
        (.node
          (.node
            (.node
              (.leaf 3690 (packHex 0 [
                0x80000000000000,
                0xbc46ca44be02d5e601793ba17417900c1ba0e0c20521a704,
                0x4c84bbf03180310006848a08003c675fd78ea34444c00001,
                0xc0304002c0ee631ad51adeca4084000471eee72fb235bd96]))
              (.leaf 3691 0x136c0f0c251310dc7a))
            (.node
              (.leaf 3692 (packHex 0 [
                0x600000000000026905292e2efb9716222,
                0xc93f0fe12500ca3888080317515fbc6d5a934e44010c001b,
                0x8050600247641da3745d5292c10600122a37d9902b4d62aa]))
              (.leaf 3693 0x2000aed4c08fb52d1b30e)))
          (.node
            (.node
              (.leaf 3694 0x44a8ee4612877517e)
              (.leaf 3695 (packHex 0 [
                0x400000000000000027bd348eaa96f18a1b0fa030800a2,
                0x9c602000789dab8e93b253d101020002bf966acbe752477e])))
            (.node
              (.leaf 3696 (packHex 0 [
                0x80000000000000,
                0x83cfda3c76cfee8c011162e15815400a3688e0c164a5b6a4,
                0x16b69b73d6802d8005bc8a08001755b03d7ca7d8ab280001,
                0x9c3040007c4da8b5daa700f74084000682003a6916652f92]))
              (.leaf 3697 0x243410fb00f72b6c3a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3698 (packHex 0 [
                0x80000000000000287c3fba9b,
                0x4c096080ddbf84604020198743810003b0be7678173fcf4a]))
              (.leaf 3699 (packHex 0 [
                0x10000000000000001b21fc,
                0x85ef222f9277c9501b60062ca30100022b38a8744b71221a])))
            (.node
              (.leaf 3700 (packHex 0 [
                0x600000000000196d12673e66709c91e0f,
                0xc3eb1501b04182564808105d8a67c9ef0c0bf1f40158002a,
                0x54506001de557f067a35430ec106000314f567ce624498b6]))
              (.leaf 3701 0x2000258413f86f809e7e6)))
          (.node
            (.node
              (.leaf 3702 (packHex 0 [
                0x200000,
                0x454e513d545f561d4d7275cb12a16dc1248e88020,
                0xcf7d477081d1ed31800018618200050077d4ed1627a372]))
              (.leaf 3703 (packHex 0 [
                0x482c928a3974ae95cfe9002a40080,
                0x20602001fa317bc3e14bbe3781020006fed3d0331297aaee])))
            (.node
              (.leaf 3704 (packHex 0 [
                0x15184f,
                0xf9652e732e46bc018e00542e301000426a6b2d180620518]))
              (.leaf 3705 (packHex 0 [
                0x200000,
                0x13da8e0d50e3d8f2441c0908a07e00319347020,
                0x2429c4420f41f069340000a0182000cb6862da509a380e8])))))
        (.node
          (.node
            (.node
              (.leaf 3706 (packHex 0 [
                0x8000000000000002891c1463cd303ec2134c204800139,
                0x34606000c7dd5c0a5fb11d18c1050003b40b083788f81f5e]))
              (.leaf 3707 (packHex 0 [
                0x20,
                0xd10f31d9338df5ee00003a2201000ad4ceec4ec9efd562])))
            (.node
              (.leaf 3708 (packHex 0 [
                0x40,
                0x2dee3858158e2573540005de2030004fd31a644906db5c6]))
              (.leaf 3709 0x100028634dbafa19d2e12)))
          (.node
            (.node
              (.leaf 3710 (packHex 0 [
                0x80000000000182b609678f9d63f4a2,
                0x38b1a2245c6db09d256120c00000000000000ee9ff606b05,
                0x41015e58c4c09c002c910c08003a19efedb1329b2f480006,
                0x50404002c372a2f47c578ca4c08400064fc03889caea3010]))
              (.leaf 3711 0x22eaa9b660eb5cfae))
            (.node
              (.leaf 3712 (packHex 0 [
                0x100000000000003cbaf108113,
                0xebbd26e45f5d875081e052a30382011b8cbae597f77a1a66]))
              (.leaf 3713 (packHex 0 [
                0x20,
                0x3467a2339293d89b040003a6201000237b5260b26900476])))))))

/-- Kernel-checked Algorithm 1 certificate for `3650 ≤ b ≤ 3713`. -/
theorem certChunk_057_ok : ∃ node : CertNode, verifyNode node 3650 3713 = true :=
  ⟨certChunk_057, by decide⟩

end Papers.arxiv_2406_06191
