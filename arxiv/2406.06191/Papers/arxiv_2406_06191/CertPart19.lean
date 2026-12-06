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
# Algorithm 1 Kernel-Checked Certificate Part 19 (`3970 ≤ b ≤ 4225`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`3970 ≤ b ≤ 4225`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_062 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3970 (packHex 0 [
                0xa0000000000443fa27,
                0xa2fd287867a46c1abaf22a36284ced449100000000000000,
                0x4dde45802e40504872426be1140fa0061f08e180cdd675eb,
                0xbc5e200b6c80240003e58a14010493eba7e56823af580001,
                0x3c30a000fbac00675fb29db1008a000e66d846a98df7e6d2]))
              (.leaf 3971 (packHex 0 [
                0xa0000000000023a9c25439a02055be,
                0xbbdd71e2a03628307811010000000000000004c5e0624ccc,
                0x6fbf87600c408f8026df0c0c00ef5dd65d70097893b8000f,
                0x9440600449723432d20c1c7cc1050007ce0fb120ee229acc])))
            (.node
              (.leaf 3972 (packHex 0 [
                0xa00000000000066e83cb9a011383c2,
                0x912f7b21f8241818a9d0e10000000000000000eaf329405c,
                0xfbd845efd940680016a40c0c00793f964ea98ba93e40000a,
                0x644060077d43cd3c9bdc11ef81050010206eeae39ead4834]))
              (.leaf 3973 (packHex 0 [
                0xe0,
                0x17ce008df42eef8f8d40003e420b000355b2ea9d6159b4d2]))))
          (.node
            (.node
              (.leaf 3974 0x23169215d0f81f076)
              (.leaf 3975 (packHex 0 [
                0x600000000000c9141e,
                0x278dec53ac7148165df1da2bb035c3bc80a0000000000000,
                0x23c0401cb8c77eac8c23b56134121007c5b8e10939051b5c,
                0xf849b36888803b8008fd0a0c04987982277239026f580005,
                0x30406006690984cbd21ecad60106003ccd964ec77a6bed64])))
            (.node
              (.leaf 3976 (packHex 0 [
                0x600000000000697f39,
                0x8349541f9e62c525af71a0245027824080a0000000000000,
                0x1a33eecadeb566c3b591ee21140f78060328e103626c4006,
                0x5a4214ec5800348007518a0c006aa86e07c92cd6f5280004,
                0x74306000b276311fe5176d18c10600bbdc5a7207fff71e06]))
              (.leaf 3977 0x1000ecb64b1ebd63f732e))))
        (.node
          (.node
            (.node
              (.leaf 3978 (packHex 0 [
                0xc0000000000058b,
                0x23a806d733ebb5326c194629c35b82fd2210140000000000,
                0x105369b99ed0a04806341440c0803f4c8c100cd1203e0,
                0x673fa33e41802b00053c8a0c012feddfe4bd6fd5b4d80003,
                0x74306000ce8de4c1b5ac350041060003ad4704cb4533c37a]))
              (.leaf 3979 0xceeb49f6c4d66dcf2))
            (.node
              (.leaf 3980 (packHex 0 [
                0x5cec9c01863f93bc22af002b00085,
                0x246020002efe2ff9875a2466410200025248766fbe9436ba]))
              (.leaf 3981 (packHex 0 [
                0x600000,
                0x55784e2702b2d9b2ea678f3910613040d75408060,
                0xaa1cb23e3c7e98a9a000014c1860002631df2beccd008f0]))))
          (.node
            (.node
              (.leaf 3982 (packHex 0 [
                0x800000000001298a722882c1,
                0x2de2fbfca768d1125c14220a4010002283e2bd7039e51f0]))
              (.leaf 3983 (packHex 0 [
                0xe00000000013dae,
                0x51f1a08ebc23a9bd1cc08e4e88138ce6c892180000000000,
                0x5c71322c32a060b27ca968443983f40279111c28000000,
                0x3361e325a9eb2def1045b80f7003cac18200bea7,
                0xc434b318915a2c0002e8080c0031cdd1c5ac2d9a41500002,
                0x38306000827c8dbe2365036e810700344797a9fad5876c42])))
            (.node
              (.leaf 3984 (packHex 0 [
                0x4b3935a7dbccc37cd5ee402a80082,
                0x44602000137fda0cf0cadb0441020002bfeb4adcdef03f86]))
              (.leaf 3985 0xe667a34989d673800)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3986 (packHex 0 [
                0x40,
                0xc088cb257af267718c000bee2030002a2d9c2ce0a7b830a]))
              (.leaf 3987 (packHex 0 [
                0xe00000000000967,
                0xc8c61dfdb44353f100b3fe3d05af072f4610180000000000,
                0x100704a12b6d3fe252b814ec2e02ed017f491c28000000,
                0xaf823214f6cc3c17919e80c00027ef1820068d5,
                0xaee3995533d911000214881001f1b67ffe8443ad2ea00001,
                0xb8308000a670ed12bf52d0300087000363d0d605057d3202])))
            (.node
              (.leaf 3988 (packHex 0 [
                0x400000,
                0x11fbbc60d95b84af585c96e5af21a34144810409040,
                0x1ee78fa44598244f9c0003022040005aed2055c78fa00c6]))
              (.leaf 3989 0x40008a03f7287f1a8a01a)))
          (.node
            (.node
              (.leaf 3990 (packHex 0 [
                0xe00000000000d17f88b78a64dc49dc7a6f53a3444950504,
                0x96901800000000000003a74987b88e9e2c33550f8c28826e,
                0x119c61c2e943b8c7c53109f9da2d00a5001ee7142000bc2,
                0x4097e5adec931d0001b1881001f1be7471e4d54739e80001,
                0x7c3080031fd34e60823638cf808700052168ebcea0f53b7a]))
              (.leaf 3991 0x21d533d6bf9ed4157e))
            (.node
              (.leaf 3992 (packHex 0 [
                0x200000,
                0x6e4fc7f3dddd034f31c00e30fa11c80c08907020,
                0x2329268bbd3ac252ec00013a1820013f86343459cf9cc40]))
              (.leaf 3993 (packHex 0 [
                0x80000000000002b6291af322,
                0x6fbcfb77191387107be04c7663810004a93b4e809c6bc02e])))))
        (.node
          (.node
            (.node
              (.leaf 3994 0x78836a64b0f2be582)
              (.leaf 3995 (packHex 0 [
                0x800000000003ed75f5fc2c57924970,
                0xa1eee4a3d05ac0728cc900c000000000000000ff683c6e8b,
                0x499fb43460c08700230d0c080049534b52901d6154180005,
                0x5c40400070cb28aadceab0ef40840002841062fbac3da462])))
            (.node
              (.leaf 3996 (packHex 0 [
                0x200000,
                0x214f4c3a34751974845ea7082073402aaac7020,
                0x178c166ab1f21e022c0000941820002064be6349f85ac40]))
              (.leaf 3997 (packHex 0 [
                0xc00,
                0xf6105646095f698fcc685606e4027aec6080,
                0x1ca0a3a9d9c8fc2e9800008e18700037188e84ca082e97a]))))
          (.node
            (.node
              (.leaf 3998 (packHex 0 [
                0x10000000000000049abfb9,
                0x75655bca4b6804b03440121ec301000305bf0e315f2877e0]))
              (.leaf 3999 (packHex 0 [
                0x8000000000000b,
                0x3a5682ac307136ce464eb222c29781f13d900ccf2fc4408,
                0x9e01df02ac804b000d2c8a0800d935185fa16e7a11080002,
                0xc830400082b79497cfaa1fa3408400025f8e980359789ba6])))
            (.node
              (.leaf 4000 (packHex 0 [
                0x2000000000000000b8ce86,
                0xcc4e43a924ece7f027400b4723020002852d0a2ca9b48e46]))
              (.leaf 4001 (packHex 0 [
                0x100000000000032567e1af15a,
                0x6f7d874f0f7188a0a4407a49e4020002703e64f573af9878])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4002 (packHex 0 [
                0x140000,
                0x4c89fec731d0817698fe7008046b097c0aa1412020,
                0x178616b63f53d7d5a52d8581780079dd181,
                0x80fc9ddbf830a1320a2e0002ba8808001a1af2cb5be5c3b0,
                0x90204000e27244b143bd4ceec08500031f649db858190336]))
              (.leaf 4003 0x3b6446e0c1b3e8cf0))
            (.node
              (.leaf 4004 (packHex 0 [
                0x300000000000063a7def5c34f1dac2f4a,
                0xea0511c154c103fe0804060069c5a8834aab2cdc01280020,
                0x5c50200056bd7fefbfb3637c41030007a214af78fff109a0]))
              (.leaf 4005 (packHex 0 [
                0xc000000000000005ec7f491446faf472dafe605180180,
                0xb8608001a626101047c3b2e5c1080015e6d8573973dbe15a]))))
          (.node
            (.node
              (.leaf 4006 0x561f80fdf2598bc8c)
              (.leaf 4007 (packHex 0 [
                0x80000000000021a860792b40,
                0x87d0676272248980bc2099416401001e46a8f5115bbc02be])))
            (.node
              (.leaf 4008 (packHex 0 [
                0x200000,
                0x331e039809693063bee9d770a009880440647020,
                0x294da478b2690ed5140000ba1820003340e5080289e22ae]))
              (.leaf 4009 (packHex 0 [
                0xa00000000000b5694bc9145b02a48d,
                0x52754a28c33c82cf7e101000000000000000150d457c99a,
                0x860bde5b69408a8024990c0c00cc52ab505dfdaee778000e,
                0xe44060006691589ed1e0ef61c10500071ecf49da5c20129c])))))
        (.node
          (.node
            (.node
              (.leaf 4010 (packHex 0 [
                0x5000000000013cfb30,
                0x9755bc2d2532222d0032043130418b709080000000000000,
                0xce345bc9444773554ac1de1040e78056228e0c04c66172e,
                0x4e3eae0d9880220003898a08000c989bcca3422476380001,
                0x283040015437d431e1635092c08500034c4ba478d924c37a]))
              (.leaf 4011 (packHex 0 [
                0x1000000000002cb12a5846c5b7d31de66892ae3d45b,
                0x7073ffa101c000000000000df383ff3362e9ca50b9f2dcc3,
                0x4837b02007a1c30000000000000000f34bcc85a582f9ebf6,
                0x35810f0046c018280fa4c20d22e5adaa2b100520009c4142,
                0x3429e723bb68a2fea20000ac881000c635cc82076f43bd,
                0xa8208000af8333dae91c9c40808800408ae3cf59de929b86])))
            (.node
              (.leaf 4012 (packHex 0 [
                0x400000,
                0xda6ccae28aafea35826fb509408a803a0187040,
                0x568f7f5eafd99e70140000ac185000b6ff7eb589bf92488]))
              (.leaf 4013 (packHex 0 [
                0x100000000000003dff027f052,
                0x92f61256bef786b0736043dca382003c11289628edc4b9ea]))))
          (.node
            (.node
              (.leaf 4014 (packHex 0 [
                0x80000000000000241e1c6ac6,
                0x5152bad3535684203b40165723810003fde26653395015de]))
              (.leaf 4015 (packHex 0 [
                0x20,
                0xad933d27d931aa3a48000b2c201000537e15c58edf412d2])))
            (.node
              (.leaf 4016 (packHex 0 [
                0x10078d,
                0xe8c8369201b8b6800f20025082810002032d7b648b98030a]))
              (.leaf 4017 (packHex 0 [
                0x80000000000000,
                0x42031bd075b0f565d16812e17017700c0358e0c1e2ed3541,
                0x799600ff9400308006750a08003583c12a27d3dde3e80001,
                0xbc3040005c67d96df8a93326408400043c83df8078618dbe]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4018 (packHex 0 [
                0x200000,
                0x397684962a079f0106bd0058719a23c42687588020,
                0xa033bd8480ccd5d440002321820003e502c3a73b5d69c2]))
              (.leaf 4019 0x2cad82e96211406c6))
            (.node
              (.leaf 4020 (packHex 0 [
                0x200000,
                0x481e076914a8474f8cd5c3751561b9418fd5c8020,
                0x75122d7a8f1bd903500001c41820003751d7abed48fb64a]))
              (.leaf 4021 0x10005233ea1d6f7354d32)))
          (.node
            (.node
              (.leaf 4022 (packHex 0 [
                0x10000000000000001fded9,
                0xd6548d3fc6a336f01ea007724301001fdb58242ce77d055a]))
              (.leaf 4023 (packHex 0 [
                0x58e7f17fe1d2b62ccfaac032400ab,
                0xa0602001f2dbbd27b58565bb01020002be90df20f12e7d16])))
            (.node
              (.leaf 4024 0xfaa9a99a9a117dac8)
              (.leaf 4025 (packHex 0 [
                0x200000,
                0x15ea192583081c71ebe83690ae0ab4052a407020,
                0x95acc82a080e363880000ce1820005815bb689f4a49cce])))))
        (.node
          (.node
            (.node
              (.leaf 4026 (packHex 0 [
                0x20,
                0x18477634ec2016492400056820100047cbfa5148339ab04]))
              (.leaf 4027 0x921969ed78b573d52))
            (.node
              (.leaf 4028 (packHex 0 [
                0xc0000000000002cd6a78c80f6ffda,
                0x46d9c57618819900dde20e10010c7744b58391ba05a80012,
                0x5440800230da3b07e8156b2d00870003def3160c52a6f50e]))
              (.leaf 4029 (packHex 0 [
                0x40000000000000016093cd2ccbf0a58fe48f604f8016f,
                0xcc602000708797e3b17a9e1dc10200024030d266d21b49b2]))))
          (.node
            (.node
              (.leaf 4030 (packHex 0 [
                0x200000,
                0x7bcb1e0538edd8967e95f6bb71de2c2c36c69c8020,
                0x3aad51dee04f92d8400029e2020006e49c6b4bb3dfa9a6]))
              (.leaf 4031 (packHex 0 [
                0x12f6db,
                0x86d38a273c5bf44012c0034d42810004f37d7069d572792e])))
            (.node
              (.leaf 4032 (packHex 0 [
                0x120000000000b7ea54b50f25a9e,
                0xc16b6e197465549130fab13922000000000000340e410778,
                0xd2c83d7de0f5d3c4d05ff04f2b9203800000000000006591,
                0x424027f66fd6b54d9684603f601900a38681ff4ec32ea5bb,
                0x68b658014e003f2a28500684f2125229957c6e80004fc102,
                0x802fc9633e8d3a765a1a000064861400d0d9985c3858faea,
                0x2820a001f2494a30b765bdc18089004d62ea2b07b727e4c2]))
              (.leaf 4033 0x10008758a3406a69ef0aa))))))

/-- Kernel-checked Algorithm 1 certificate for `3970 ≤ b ≤ 4033`. -/
theorem certChunk_062_ok : ∃ node : CertNode, verifyNode node 3970 4033 = true :=
  ⟨certChunk_062, by decide⟩

private def certChunk_063 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4034 (packHex 0 [
                0x8000000000000010dac19d2a,
                0x8a72d15f86fe840038201472838100031f4af50e6186766e]))
              (.leaf 4035 (packHex 0 [
                0x600000000000022ea8c83fd1cd3a7,
                0xcdfc7f361dc218015c488e0817513a72321c628b8b480018,
                0xc4402000fd54cc6a79ffd10f0103000259e8abe1c1dfa922])))
            (.node
              (.leaf 4036 (packHex 0 [
                0xc00000000000025e2e8c979d0ca3c,
                0x26f775761b81db811d778e1003a7cae65ebf199ae3980015,
                0xb040600186e256b6178c1d00c10600036d361e8cc1ff1e00]))
              (.leaf 4037 (packHex 0 [
                0x18000000000001616f7e710db,
                0x3a7ce3ee3bc487f0924064cbe3830003e5d56ad119f12e72]))))
          (.node
            (.node
              (.leaf 4038 (packHex 0 [
                0x6000000000000033fe3f7bd1859ab,
                0x2186b4c215414f009f6d8e08003be27fe1c3ed030fc0000e,
                0xb44040022e3d08148f36bd6600830003ff1ecaf3469847ee]))
              (.leaf 4039 0x33c1341e80be59834))
            (.node
              (.leaf 4040 (packHex 0 [
                0x6000000000010304ced0425c3f020b4ef,
                0x1e3f1d42ac833ee988080f2740c54b5814fbdcac01d40046,
                0x34506002352ef408c19fc3380106000650a9e644b15025f6]))
              (.leaf 4041 0x848264e21b77ea686))))
        (.node
          (.node
            (.node
              (.leaf 4042 (packHex 0 [
                0x800000000000003fe3b53986,
                0xbb04735f3e7684c047401e61638100037fe8d0c5d90a73f0]))
              (.leaf 4043 (packHex 0 [
                0x200000,
                0x311b3fc537bcc9113c9b4ad0a209c804721c7020,
                0x21173c25b93f6eee900000be182000661f8fc90eda42430])))
            (.node
              (.leaf 4044 (packHex 0 [
                0x400000,
                0xa5843c9a823622b3163acf08e0830034da47040,
                0x45a03fc3a3f5b53b00000a4184000216797c9681b78a36]))
              (.leaf 4045 (packHex 0 [
                0xc0000000000000051717bf01e31da,
                0x62bb663e1140fb8062f58e10005b90e0fad4dcbffb68000a,
                0xb4408005870feaf59fff99550087000fc022882e6f7f7d16]))))
          (.node
            (.node
              (.leaf 4046 (packHex 0 [
                0x108968,
                0xf9c69ada9d1258400c6001a542810074e6bcaa3aa9601974]))
              (.leaf 4047 (packHex 0 [
                0x3000000000001365cd929e3a2208e60b5,
                0xcc9b1621d0c1b3bf880406ae2f14d47876c752c40168002d,
                0xa4502001192ca2c73083e8c201030002791f47616c6ed594])))
            (.node
              (.leaf 4048 (packHex 0 [
                0x200000,
                0xf91bd0a55fa62f577417df7315e1c8c1a79988020,
                0x70df13dd99f81fa200001d21820004a0d6642168a0d41a]))
              (.leaf 4049 0xe5c4a845f71328e12)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4050 (packHex 0 [
                0x80000000000001,
                0xc108f8428087971d901603e1d02030145bc8e0c5cfb96f48,
                0xfd2609af23803e0009968a08005fb6453445cde9ed280002,
                0x403040015bb124f0ac4e43bac0840002b837e9deacfb43be]))
              (.leaf 4051 0x2feb03f9b57d82ae84))
            (.node
              (.leaf 4052 (packHex 0 [
                0x1000000000000022b0d12daad,
                0x97f5182589ac86006260341763820004cbdc25412638efa0]))
              (.leaf 4053 (packHex 0 [
                0x9000000000010792340f997579b95d5dd,
                0xdbe31d82b6c353ff480c2d2a7547d26ed4746d6401d80047,
                0x5c50a004a69c3952d7176ce4410900025c0cc00ab0dbcade]))))
          (.node
            (.node
              (.leaf 4054 0x18e44a4be08e784748)
              (.leaf 4055 (packHex 0 [
                0x100d63,
                0xae66aa1d0b98db80084000d722810003fe058b730fc50622])))
            (.node
              (.leaf 4056 (packHex 0 [
                0x30000000017926e2705dfe6dde2aa811d,
                0x15b721633b0472d0c9043549b5b867a379da16dc02140056,
                0x9850200197afd98bbb9417ee41030008a0a7bfdf1c5ef8a0]))
              (.leaf 4057 0x218e96563730cefde))))
        (.node
          (.node
            (.node
              (.leaf 4058 (packHex 0 [
                0x40,
                0x329c0cf3a9495385d08000a402030003c202ec620deda166]))
              (.leaf 4059 (packHex 0 [
                0x40000000000000042c4f275c9849b6ae2e5d2053c0191,
                0x5860200027fa37b207661566c1020003559ccaf6656a6a16])))
            (.node
              (.leaf 4060 (packHex 0 [
                0x600000000000004d31236eedeecd9,
                0x9087983a16015f80ac8d8e0800b32b0f045c7a959dc8000f,
                0x80404000f311f94db61f5a9c40830003b0a1488f034fe374]))
              (.leaf 4061 0x20002298995e502ae7eb8)))
          (.node
            (.node
              (.leaf 4062 (packHex 0 [
                0x1002bb,
                0x1e6b65d3af3081c008e000f6428100036cf8fcd4215abffe]))
              (.leaf 4063 (packHex 0 [
                0x500000000001a6425e,
                0x2ee0797d1aee2e1525121a34104805b09080000000000000,
                0x1025dff0fb7d2a4ead2560610c0f2805cd70e0c0561b8999,
                0xc87e289f9200230003bd0a0800375a52e7f28e8696b80001,
                0x34304000074789bc21601206c0850002b65f7bcfcc91147e])))
            (.node
              (.leaf 4064 (packHex 0 [
                0x1000000000017aa4544c3fb31e9a809b1762e655c92,
                0x38fdabb921c0000000000012e5add6b88f5a92a2345649c4,
                0x6054003f802203000000000000009705939dcc56889bc8b9,
                0xc78182007f2a1828ae0c277019a48aabf75006f000fea142,
                0x1b9d11f238435601c70000fe881000082d2c39bc70685a,
                0x2080032a510adb40ac78774088011029c49c2e3454c970]))
              (.leaf 4065 (packHex 0 [
                0x80000000000000,
                0x12c6a3b8f26c4df13cb81ea12410c006dba8e0c0a8d82680,
                0x6f4abf5813802600043d0a0800446dfde08a4e1db7e80001,
                0x4c304001cfcb76da0a8672f0c0840003275ef3d7c04c2d2a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4066 0x699363a6bf281a274)
              (.leaf 4067 (packHex 0 [
                0x200000,
                0x1ab4f0a35ca9bf53f90ebcb0ba0be406279c7020,
                0x16b002c0dbe887ed740000e018200032a1062787e8609c6])))
            (.node
              (.leaf 4068 (packHex 0 [
                0x10129e,
                0x9d4523c1edc87b0009a0011902810003e83d749d25f7991e]))
              (.leaf 4069 (packHex 0 [
                0x200000,
                0x1eda6d78327c8a32617a26d0ba0bec062cd47020,
                0x1c5eaafc8ed1d1bd4c0000e018200028849a001bc26b256]))))
          (.node
            (.node
              (.leaf 4070 (packHex 0 [
                0x80000000000003,
                0xbd5490d3382f645ca032aae1c01eb812d590e0c712f1303a,
                0x8e3fe8e9bd803b80090b0a080081f23882cab3be2cb00002,
                0x28304001cbb95a708375ad4b4084000276761d27f61f414c]))
              (.leaf 4071 (packHex 0 [
                0x20,
                0x2371c57516db5828e40005a82010005824264e1f1b562b0])))
            (.node
              (.leaf 4072 (packHex 0 [
                0x2000000000000001961446,
                0xa9b2404ff460fad035c0130c83020002ae154cd0bd1df85a]))
              (.leaf 4073 0x10004a5efeef2f75da18c))))
        (.node
          (.node
            (.node
              (.leaf 4074 (packHex 0 [
                0x200000,
                0xd02c90ac7c2e4bc5926a050920874037c707020,
                0x106ca5a08d0802ab240000a818200048e51ca48f5d7b376]))
              (.leaf 4075 (packHex 0 [
                0x400000000000000154a078bc645f61c37a65a05f401f0,
                0xe460200159fbb9de77ffff0d41020016ae112433f8855cf6])))
            (.node
              (.leaf 4076 0x10081fad67afde1f0b0de)
              (.leaf 4077 (packHex 0 [
                0x30000000000017641a05d35b4e3113cd1,
                0x46b31561bc01940f880404668c4e02e2f28cb77c0160002b,
                0x6450200117c8467a4d6990ca4103000232a3e3c521d74116]))))
          (.node
            (.node
              (.leaf 4078 0x60cb6cb8bdcd9bdce)
              (.leaf 4079 0x200eabc64af3e34f6))
            (.node
              (.leaf 4080 (packHex 0 [
                0xe0000000000734a,
                0xa8360c11e3ca574ae7864686f28a0a3e92180000000000,
                0x7fcb971803c9f19f4f39598434037901fe551c28000000,
                0xcecee99232b49be3689180de0032aa18200878a,
                0xfdc9b5519aab9d00028388100049f0ae1db439b50b500001,
                0xfc30800389a20dcb90bf4e9f4087000c75805ce6d483b4a6]))
              (.leaf 4081 (packHex 0 [
                0x20,
                0x12db0065acd3ca6ffc8000a6820100021964566fc9fda666]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4082 (packHex 0 [
                0x200d2d,
                0x41ab7b8edcc334e00a60013f82830006e0aab32200fd0e66]))
              (.leaf 4083 (packHex 0 [
                0x10eff1,
                0x6e82c3dd82bbdde0106002a62281000256c660bd75d05624])))
            (.node
              (.leaf 4084 0x6f4d81a38154d0d44)
              (.leaf 4085 (packHex 0 [
                0x302895,
                0x7ca4687dd8c7ab600c200196a2840005c46778fefc3a68ee]))))
          (.node
            (.node
              (.leaf 4086 (packHex 0 [
                0x1000000000000004a1bf67,
                0x1618d56cbc112430370013bf8301000408b2852baad0d2de]))
              (.leaf 4087 (packHex 0 [
                0x200000,
                0xd2fe1d63791beea8c6f199c918420e42184088020,
                0x7769842288055058000020c18200022262f58f093e0d1c])))
            (.node
              (.leaf 4088 (packHex 0 [
                0xc00000000000a72,
                0x19c9c1e5a880bc5088ca3a2f83fe83fe5510140000000000,
                0x83066774d8b5d91b1cc6ec40de8050878c10994baa7a3,
                0xe94438e44f80300006578a0c0012cf33ee6b52b516480003,
                0xfc306002df70c70aec93ca940106000f484c3cc8eb699570]))
              (.leaf 4089 (packHex 0 [
                0x800000000000132f26143d59,
                0xd9c46eec0345875082c053a4c381001e6ebde990c81666ba])))))
        (.node
          (.node
            (.node
              (.leaf 4090 (packHex 0 [
                0x1006df,
                0xddea8f2f773c3e20082000d42281000463a86869638a86f6]))
              (.leaf 4091 0x5591db419a702d7ca))
            (.node
              (.leaf 4092 (packHex 0 [
                0x140000000000000241f3febcad4cf98,
                0xb7de1621a01bd80ffd50e20000000000000000675486dfd3,
                0xbfbdd0702dc054000ffd8a1c029610605b38a856d2080007,
                0xfc40c01286f129cbe352384dc10b0004f0e723ab1338f91c]))
              (.leaf 4093 0x10002c827e12c95a4da7a)))
          (.node
            (.node
              (.leaf 4094 (packHex 0 [
                0x140000,
                0x586f27e01ec5c2aabad1cee8c5606f60658f82020,
                0x68e76776ba9f097a64fa9812600509d181,
                0x800c3c52ca6320d2ad4c0001ff880c00185ee0c356a21f0f,
                0xb0206000cc605909a6c389b1c0850005b3fbda4f9d96b806]))
              (.leaf 4095 (packHex 0 [
                0x140000000001,
                0xcaa411241bee76e822f493df4e4686f68a13e59224000000,
                0x15a950049009b69d1e5ebc3d446854703ffda204000,
                0x70e8dd5c46c25fa07d398384603fe01965238,
                0x78da38d58b7610dc6843001840050a0306017415a00b9129,
                0x32664e0092000ffe2850018208dff77dfcd8bbe000196102,
                0x801affa0d352db21066d0000280614004bd4f1613e8a06c3,
                0xf020a00612a9c23fd5bdfdf3408a0002d8ce354aa672fd12])))
            (.node
              (.leaf 4096 0)
              (.leaf 4097 (packHex 0 [
                0xa0000000000559f1d6,
                0x1866a363bd3f265488523437b850a5e89100000000000000,
                0x179b6f7353c98085c67dc5211810000659b0e1807db805b9,
                0x54d693160780248004000a1401648fda7e480917f0100001,
                0x4030a00102d2a236556bf2edc08a0009fc6c569244f36274])))))))

/-- Kernel-checked Algorithm 1 certificate for `4034 ≤ b ≤ 4097`. -/
theorem certChunk_063_ok : ∃ node : CertNode, verifyNode node 4034 4097 = true :=
  ⟨certChunk_063, by decide⟩

private def certChunk_064 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4098 (packHex 0 [
                0xa000000000003f47c1e1c03efd6627,
                0xe3ae44a2b037b832d039010000000000000002a555337822,
                0x78b016d074c0930028538c0c012c5384a51a61b03db00010,
                0x404000140bdeadafd458118105000295079ed4e491e23e]))
              (.leaf 4099 0x38e1dfbda59d04774))
            (.node
              (.leaf 4100 (packHex 0 [
                0x140000000000051,
                0xddd84cc90460a657cf317b61a41bd81002a8e222a2d2caf3,
                0x5ea3653ae480540010018a1800599cd131cff1d048900008,
                0x40c003a2149f65e9c99bb8410b0002af22afd51486923e]))
              (.leaf 4101 0x1001505d1ac35735c9a4a)))
          (.node
            (.node
              (.leaf 4102 (packHex 0 [
                0x1000000000000001316013,
                0x49211c39be7d181031a010a40301001b13493f5d7f758344]))
              (.leaf 4103 (packHex 0 [
                0x40000000000000024ff5ea81039e769f00c8e04b80152,
                0x686020006ffca8731bc9ebe90102000440287a4d1b609896])))
            (.node
              (.leaf 4104 (packHex 0 [
                0xc00000000000421,
                0x1aaea4ba50118367273e262f84008401aa90140000000000,
                0x1b3d46602fec808d82a508c0df0050bd0c10054903f56,
                0xf98005b812003080065b0a0c001cd16466e030ed2a180004,
                0x30600196192f6bbdb7918fc106000a1e31b895982bcdba]))
              (.leaf 4105 (packHex 0 [
                0x8000000000000df8d9353639,
                0x9eaaf576fc8d8890a2a07848440100022869b6bebe928866])))))
        (.node
          (.node
            (.node
              (.leaf 4106 (packHex 0 [
                0x40,
                0x29fac67633f3ef08c400068620300035910b274637b5338]))
              (.leaf 4107 (packHex 0 [
                0x200000,
                0x810d405de8e032f83ede5c59f1e22c9c37ad008020,
                0x1ab72dcc20cfef7a6c0002a220200198d8d860a93fbff5e])))
            (.node
              (.leaf 4108 (packHex 0 [
                0x200000,
                0x430114bbab6c5f65ba43ab08c07f80328087020,
                0x4bd89b42d924230b00000a01820002383e5a7dc7c4b776]))
              (.leaf 4109 0x20004ad8912aeb7ba025a)))
          (.node
            (.node
              (.leaf 4110 (packHex 0 [
                0x200000,
                0x56abe2c0275fedc9cec99af0a60a2804bbb07020,
                0x32deb48c1614f82b080000c41820004f0e2892733367408]))
              (.leaf 4111 0x41f86765b69005a38))
            (.node
              (.leaf 4112 (packHex 0 [
                0xe00000000004939,
                0x692f9f26c04e19166eff7e46c6fb0a1e6712180000000000,
                0x3b9990bbf3b8a43e6097a4d434837d0201aa1c28000000,
                0xd46e7398d51594f8c4d880df0032ed1820059b4,
                0x73201405f79d690002860810006cf9be92ad0bf694f00002,
                0x308007af6fac032ce78fff008700033ab21ccf22bb9cd2]))
              (.leaf 4113 0x27193a56f83f08848)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4114 (packHex 0 [
                0x200000,
                0x169e27509804b42df24215530ee10a40ac5087020,
                0x35f4b9fe01a071bc1c000128182000d202d73075ee020b8]))
              (.leaf 4115 (packHex 0 [
                0x400,
                0xbedb963baade66f58c91ea0694024c106020,
                0x42243ad484e847c3ec00008818200029a6be6fe81530d6e])))
            (.node
              (.leaf 4116 (packHex 0 [
                0x116a84,
                0x7e2f97d20b148bc013800388e2810003c246c6a7460c1aba]))
              (.leaf 4117 0x100043362fc7805bef8d2)))
          (.node
            (.node
              (.leaf 4118 (packHex 0 [
                0x1004d5,
                0x312760d8641aa30008e000f34281000e0125709bf1b283aa]))
              (.leaf 4119 (packHex 0 [
                0x1da1b3,
                0x4ba221281659ade01920055ac30100029cd6fddebcd27c68])))
            (.node
              (.leaf 4120 (packHex 0 [
                0x20,
                0x11ec919c3138020fddc000bcc201000620e324d1beeb309e]))
              (.leaf 4121 0x10004a997d33ae0b7d63e))))
        (.node
          (.node
            (.node
              (.leaf 4122 (packHex 0 [
                0x200000,
                0x8c37e75634c6a9501dedac50fe12300c7cec7020,
                0xbbc0562b3ae78758000013e1820004389c7decacada6d2]))
              (.leaf 4123 (packHex 0 [
                0x20,
                0x2850d90fc7b83ee5d80004002010004d93f14c69b4ce82c])))
            (.node
              (.leaf 4124 0x100057770f363a267641e)
              (.leaf 4125 (packHex 0 [
                0x18000000000000013adea352b,
                0x98fd14d5ce0d84203aa015f8238300030195b1b9c2a6493e]))))
          (.node
            (.node
              (.leaf 4126 0xf741f5e9642818a8c)
              (.leaf 4127 (packHex 0 [
                0x800000000000082581cd7f25,
                0xde44e84f486b883099006c9764010035b0fb5c997a38415a])))
            (.node
              (.leaf 4128 (packHex 0 [
                0x1c00000000000298f5333c3c8723828e9b19f44,
                0x6854d040802203000000000000000db23b4b8b116338d8d9,
                0xd981850080d5182873ead8f23590a9d8d81006f001015142,
                0x1083a8968961f4cd3a00010088100063c25c49768967ee,
                0xf8208000b4537eb186bb08d5808700032dd6926472398388]))
              (.leaf 4129 0x16720a57ce915b368e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4130 (packHex 0 [
                0x3000000000004208313c8e4bb5439fcfa,
                0xd95b1f82f8c3def208041a50e87ac10edb91b22801f8004e,
                0xd85020006f22cbda17c83fdc0103000ff7a4b1a59a07d98c]))
              (.leaf 4131 (packHex 0 [
                0x6000000000000108272d389c27bad,
                0x295917361981b080f3b88e0801188326b1657cc6d8d00013,
                0x7c404003985ceb9a06d30a08c0830007dd58c042d32bd634])))
            (.node
              (.leaf 4132 0x10004f91e14220141aece)
              (.leaf 4133 (packHex 0 [
                0x40,
                0x50b62b92613b739200004e020300504d61829f947d886a]))))
          (.node
            (.node
              (.leaf 4134 (packHex 0 [
                0x20,
                0xc232e44dd3ec15fc400050e2010002d349c2e7701a7cfa]))
              (.leaf 4135 (packHex 0 [
                0x80000000000001142b783e78,
                0xbff6d662592d87c08ce05ea9a38100046cccb2ce772d4ac8])))
            (.node
              (.leaf 4136 (packHex 0 [
                0x80000000000000,
                0xc6f6a0553a75bac2dc8b31619c1b200f5420e0c253fa9774,
                0xdfe5500e6e80368007be0a0801fc003f3623207f32f00001,
                0xf43040009c003c9dfdad000b4084003d3fd34e65060f38be]))
              (.leaf 4137 (packHex 0 [
                0x100a1a,
                0x44dc58493474e4200a800144628100055a5dbbc3ed43e5ce])))))
        (.node
          (.node
            (.node
              (.leaf 4138 0x100067853dbf0b35ba386)
              (.leaf 4139 (packHex 0 [
                0x80000000000039,
                0x410491bdb367655bb69f83a29c35a82fbff900fb3e73df3b,
                0xa585e82e23805b0012280c080096191f6921663ab9600003,
                0x70304000e1fd62236410220740840013d0367e2aa744e436])))
            (.node
              (.leaf 4140 (packHex 0 [
                0x60000000000030ed29c6ccb0ca92019c1,
                0xa3eb19c23d0269fa48081b36bc1597b7f16bbe1801a00039,
                0x8c50600223d29358b2fe32a4410600021692a3b6e35ee8ae]))
              (.leaf 4141 0x200028f40e68944007ef0)))
          (.node
            (.node
              (.leaf 4142 (packHex 0 [
                0x471b5f4781e82f7c3b2e40260006c,
                0xc5020008f10dc00d7a0643a41020006e72e1694693907f6]))
              (.leaf 4143 (packHex 0 [
                0x101342,
                0x4db25b8197e91400090000fc2281002251275cd29acfee02])))
            (.node
              (.leaf 4144 (packHex 0 [
                0x300000000000028306c5d373b6af2f6b6,
                0x3563100128c0ce70c7040439afaf1a04e48f2538010c001b,
                0xb4502000da3c7549edbe4c774103000294d8b2554d8319ca]))
              (.leaf 4145 (packHex 0 [
                0x20,
                0x406ec428676a1098b00007ba201003eeab6a7662e1c8bca]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4146 0x4b24bef560a32e608)
              (.leaf 4147 (packHex 0 [
                0x400,
                0x6505202ff5066a9962798a06f002827c6020,
                0xc17cc9d5f3668696400008e182001838b5c47627299d48])))
            (.node
              (.leaf 4148 (packHex 0 [
                0x200000000000000027f1c8,
                0x84a7ea6a937f1af00c00019422830002cf8427c2ab7fe7fe]))
              (.leaf 4149 0x2000482561a47bdcfeb08)))
          (.node
            (.node
              (.leaf 4150 (packHex 0 [
                0x80000000000027418b66543d,
                0xae07d6aa8a2e8910b08089c1040100380dbcd08bf5d7f106]))
              (.leaf 4151 (packHex 0 [
                0x600000000000001c18eff235ae5a5,
                0xefe4bf7e1140fc0063188e08004610802c87181ad398000a,
                0xb040400119a0fb3fd78e5adb8083000499021fd668121d42])))
            (.node
              (.leaf 4152 (packHex 0 [
                0x40000000000000003fc1fbc9c5c90c204011e035c00bf,
                0x8060200072ffa9e78e7ab5744102000229266d06c0c6deba]))
              (.leaf 4153 0xde0e7aaafb19e0ef4))))
        (.node
          (.node
            (.node
              (.leaf 4154 (packHex 0 [
                0x40000000000000003820928116a2b1491b07604f80170,
                0xdc6020000e18e12bbce33b5f810200027f2abf4199793e26]))
              (.leaf 4155 (packHex 0 [
                0x600000000000008918145d76a0b85,
                0x5156da0616c16e00b8b88e0800880a0a624b18001ef00010,
                0x34404001198b38ecdc381d7ac083000253773d822b0f18c0])))
            (.node
              (.leaf 4156 0x2467f5a0329521636)
              (.leaf 4157 0x40003c6b0463011ee8cba)))
          (.node
            (.node
              (.leaf 4158 (packHex 0 [
                0x600000000000001fcabb384574832,
                0xac39578a150149809ad60e08003ff70ba7bceb493e48000e,
                0x64404000505c13c4887b7e0040830005d0045ab26f31f7d2]))
              (.leaf 4159 0x239c8bb8fbb5b4184))
            (.node
              (.leaf 4160 (packHex 0 [
                0x2000000000000b17635da99,
                0xf23b3186591e70c4e86210521c2203800000000000005f03,
                0x16389f8755a28cd5308470408019cbc38659f9361c39db2b,
                0x605cf201540040d42850052a8da23059704df70000517102,
                0x800fb060fae52b870c7d000066061000136305ef81c37e31,
                0x48208000056a63386d43e5a200880005877ad7710cc1b50e]))
              (.leaf 4161 (packHex 0 [
                0x80000000000000,
                0x1c1fc08921c48d6738505c614c1458097d60e0c0eaae69b2,
                0x83752f8ac0802c0005670a08000191f08cef71669c780001,
                0x883040004db6fbf814085d49c0840005bd9001960279bf6e])))))))

/-- Kernel-checked Algorithm 1 certificate for `4098 ≤ b ≤ 4161`. -/
theorem certChunk_064_ok : ∃ node : CertNode, verifyNode node 4098 4161 = true :=
  ⟨certChunk_064, by decide⟩

private def certChunk_065 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4162 (packHex 0 [
                0x80000000000055cf422028a6,
                0x28f738080ce18d212701444c44010016ceae676d193df022]))
              (.leaf 4163 (packHex 0 [
                0x20,
                0x16b2f6dfd44c4de31c00038c2010002f9f45029243b7f6a])))
            (.node
              (.leaf 4164 (packHex 0 [
                0x1b46a9,
                0x462febca4b6169401d8007082301000200b81db3310f4daa]))
              (.leaf 4165 (packHex 0 [
                0x600000000000002639a57538db186,
                0x15f6ed6a140135008b258e0800319eb62bd33a086700000d,
                0x6840200003896134b129058cc0830002ee4ed580e22e9af4]))))
          (.node
            (.node
              (.leaf 4166 0x3cda4ce17dc579492)
              (.leaf 4167 (packHex 0 [
                0x164e0a,
                0x81e9cb28eb19bc40178004d063010003b465acd4d6aab782])))
            (.node
              (.leaf 4168 (packHex 0 [
                0x60000000000000f21396f9fcbaaf2b3b9,
                0xc75b134180013d12080803a41c020c2b8bdcd59c01400024,
                0xdc506000c00da89c8cac2e76410600033445c12c71547dd4]))
              (.leaf 4169 0x33c87f886a696193e))))
        (.node
          (.node
            (.node
              (.leaf 4170 (packHex 0 [
                0x4000000000000000c3724f3dbb5cc1855137e04300115,
                0x34602000f58252cc16081ea14102000279fc5048dcdc8e06]))
              (.leaf 4171 (packHex 0 [
                0xc0000000000003a,
                0x8e39d8329ef972d94d21ce2542db8248c690140000000000,
                0x6893de79ee3cc62389696c0a80032878c1011b502766,
                0x1a77eede1a802680045d8a0c004a7bc4df66de5a83900003,
                0x4306001103bc1f5bc0556e281060002a8790c61e05dd10e])))
            (.node
              (.leaf 4172 (packHex 0 [
                0x60000000000001a7de444ab5a43ca,
                0x442e178a1b41d70118d70e0800b6637467d55dc3c9400015,
                0x684020010d0848636bfe7be2c10300060b90d7e437cd8940]))
              (.leaf 4173 (packHex 0 [
                0xc0000000000000003a97988d5d3c560238abe037800cb,
                0x20608000de4a6dab6fe8c9bd81080022228634530570899a]))))
          (.node
            (.node
              (.leaf 4174 0x3f91af39a02a47492)
              (.leaf 4175 (packHex 0 [
                0x40000000000000002be9e0fbb964ed28bef7e03a400db,
                0xc86020007d08cb1b9144ba6cc102000adc8b11c12bab5a60])))
            (.node
              (.leaf 4176 (packHex 0 [
                0x200000,
                0xf5d6564302eb15ff1eba7509c09340404f47020,
                0x163fe28758498adef40000b4182000fa88214be553aa3fe]))
              (.leaf 4177 0x3d77355baa28140b2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4178 (packHex 0 [
                0x200000,
                0x3eec6de9286119f8e6075d0aa0a7004f5307020,
                0x7fc389b53692ce5240000c81820007e0ac47135a5ae52a]))
              (.leaf 4179 (packHex 0 [
                0x30000000000043107df6d83b3b100acfd,
                0x13331a424f828b77880414bc0f24678361c1013c01a8003b,
                0x94502001952880041b662004010300034e627d2180448fce])))
            (.node
              (.leaf 4180 (packHex 0 [
                0x600000000000008c54b27fd29f3ad,
                0xbb25708a18819900ddff0e080060f0c0113affbaf2080012,
                0x4c4020007a3ab37584f0b2c94083000230668594b4aff3f6]))
              (.leaf 4181 0x3001870685293bc942cf6)))
          (.node
            (.node
              (.leaf 4182 (packHex 0 [
                0x8000000000001d,
                0x1634b88ffc23ac59f56d0362a0361030544100f8e8d09fa1,
                0xa594f0e9dd005b8012500c0800450251464c895bbc580003,
                0x7830400025317ea8464dbae94084000206a8ed2173823156]))
              (.leaf 4183 (packHex 0 [
                0x20,
                0x15efe1b9ec4171a47000085c20100022cd3e2a11a57650a])))
            (.node
              (.leaf 4184 (packHex 0 [
                0x102d93,
                0x9fcbbfabd1b583000a400137028100023086ee3f4736acf6]))
              (.leaf 4185 (packHex 0 [
                0x112d24,
                0x83a3f980387747200da001ee228100048af0a1a99489b4b8])))))
        (.node
          (.node
            (.node
              (.leaf 4186 (packHex 0 [
                0x106a7b,
                0x630c6e380a3c83200e00020a02810002dc9b2cf54606706a]))
              (.leaf 4187 (packHex 0 [
                0x20,
                0x299741ac8c54dac6f400066a2010015fde9349f7062fffc])))
            (.node
              (.leaf 4188 (packHex 0 [
                0xc000000000000002ae2ba3156a,
                0xd870799fd7c0c680428d8c080037a68dcb14c2732c480008,
                0x3040400132f9704e7c67bc03008300032a3b950d2162de46]))
              (.leaf 4189 0x100071ceab71ee9d23dc6)))
          (.node
            (.node
              (.leaf 4190 (packHex 0 [
                0x12ead4,
                0x5172d0ba8af06aa00ee0024122810012801e084e5dc898ea]))
              (.leaf 4191 (packHex 0 [
                0x40000000000000009f6192f50979a31986c6204580126,
                0x46020019c4a1ba5bf7c4502c10200255db546924722123e])))
            (.node
              (.leaf 4192 (packHex 0 [
                0x1000000000000002fe4b27aaa,
                0x526aabfd204a841039e0157a63820003e23ad0f131af72ce]))
              (.leaf 4193 (packHex 0 [
                0x80000000000002,
                0x5ff962a91b4c5dcd5371e5e1c81f8013a558e0c470a9d188,
                0xc2431144c7803d0009528a080011c806c12b5ab7ce180002,
                0x343040001ee7a29180f57f39008400020f87315e4e6b03bc])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4194 (packHex 0 [
                0x200000,
                0x1311e47525721a899b7afb1b0f4115c0b8fdc7020,
                0x538f498b8a5ca4abc000132182001126584680546f0bd8]))
              (.leaf 4195 0xa2902858c0eee2e26))
            (.node
              (.leaf 4196 0x1000944e7885c6aad58b2)
              (.leaf 4197 0x20002ab597b9b6b42d182)))
          (.node
            (.node
              (.leaf 4198 0x32aeb224d231249ba)
              (.leaf 4199 (packHex 0 [
                0xe0000000000062dd5cb6df011b8e69209328e2c83a90373,
                0x73101800000000000002443a727568feb735bd5af4230201,
                0xcc2e1c29aa5bdfd95269df04ec5008c0017981420035fa,
                0x93bbcaed60756900015d08100024dd5d10fb93b59fc00001,
                0x403080021eb777e151a42ef0c0870002589057c61c29843a])))
            (.node
              (.leaf 4200 (packHex 0 [
                0x80000000000000,
                0xa96bf692ca4dc0e070f298212410d006e718e0c11601aecf,
                0xd54aeec7300260004410a0c0254c29a450be9bb08300001,
                0x4c304000385a24f83c71a5d18084000212e658b3658e649e]))
              (.leaf 4201 0x2ab10be2b43aa5ac0))))
        (.node
          (.node
            (.node
              (.leaf 4202 (packHex 0 [
                0x200000,
                0x3dd3cb9f4c05b88adb8f284371ce2a2432a6dc8020,
                0x653ca10f476c3fff40002821820002c013c02fb8a12a1e]))
              (.leaf 4203 (packHex 0 [
                0x3000000000000b12fe4f543e429912cbd,
                0xd7db1541b6418b2dc804055de74e3938302c9eb0015c002a,
                0xac502000a823bd5fe7637deec10300026a9185badcf1c412])))
            (.node
              (.leaf 4204 0x2a9f006e1390394ea)
              (.leaf 4205 (packHex 0 [
                0x600000,
                0x251b22de57db75a72fb54cf0b00b000565e87080,
                0x150e1003ca003876a40000d0187003a7227031496c2d856]))))
          (.node
            (.node
              (.leaf 4206 (packHex 0 [
                0x100000000000000039f6fa,
                0xabdfecfb98bc5e702320095b83010003ea5729d13741d30e]))
              (.leaf 4207 (packHex 0 [
                0x800000000000025bf6579b70,
                0x3efafa0d062186206660379e638100027732c0b34b8dcbe2])))
            (.node
              (.leaf 4208 (packHex 0 [
                0x20,
                0x11fea8989a8064813c00042420100028101049104118b2a]))
              (.leaf 4209 (packHex 0 [
                0x8000000000000f8a138e31b2,
                0x91d343c7b1a68740812051db6381000326c8b880f08b008c]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4210 (packHex 0 [
                0x100000000000000c86c1718cb,
                0x36c60a00b77a849043801bd4e3820002058af381968546b2]))
              (.leaf 4211 0x49828b4dd7d54066c))
            (.node
              (.leaf 4212 (packHex 0 [
                0x70000000000b9da596a,
                0xc310fc2fe28e0472e92ca4d6c8b909090c0000000000007a,
                0x593f07c95440ee88998e0e20024e81996b0e140000000000,
                0x197b5aa9a2072803e7ca3c08c8025880c10034c6d178,
                0x9ae78b2f6b00218003708a0c0014849957ad8249cb380002,
                0x8430801f9ad4b67c19db83d581070048c94626531a9a2260]))
              (.leaf 4213 0x200223d70ed0f32ba4ad6)))
          (.node
            (.node
              (.leaf 4214 (packHex 0 [
                0x10120b,
                0x8eac7571a26103e00a80014382810007d77a4bbe725917e6]))
              (.leaf 4215 (packHex 0 [
                0xc0000000000012f,
                0x20b889e00950f05c7dccf628032982b45390140000000000,
                0x18f53f04922a82ec37a9ab40b7003a250c100e2a5c97a,
                0x2195f6cef00290004e20a0c006e260e894ccb81b2080003,
                0x44306002bd3fca0daf1ac774c10600031f5a4a4f6fc71282])))
            (.node
              (.leaf 4216 (packHex 0 [
                0x1000000000000000417568,
                0xb65d3e9a46a29ff027a00b7503010005b03ceb996791a5e2]))
              (.leaf 4217 0x100a086b33053a4a9b642))))
        (.node
          (.node
            (.node
              (.leaf 4218 (packHex 0 [
                0x200000,
                0xa73a92bcad5dd0352b7fcb0a409e8048af07020,
                0x124bfdfcf2b5c219240000c01820037cf98002b9e708094]))
              (.leaf 4219 0x1108182f38c1922de4))
            (.node
              (.leaf 4220 (packHex 0 [
                0x6000000000041c4847,
                0xeae7982d49e1985fa232463a2856a05c90a0000000000000,
                0x4a2a59e32df2eed2a624a0e16c16e00b8bf8e1022e0347f5,
                0x6a9e042cdc8048000c500a0c005d8a2ca6bedbe5abb00006,
                0x9040600157b0e1d41fe53e9a4106000a738a229d0bd1ef54]))
              (.leaf 4221 (packHex 0 [
                0x2400000000000001958b2efce64,
                0x359526790e40c68042aa0c1800b10e768bb078bb7db00008,
                0x3440c0012d639663408db979c08b00024d6339fea34a2df2]))))
          (.node
            (.node
              (.leaf 4222 0x670d8c91b1cb3213a)
              (.leaf 4223 (packHex 0 [
                0x140000,
                0x18e953be627ebd950d20a0cd3c57872806a65a2020,
                0x5a1366e7a584d02bb153b812c005395181,
                0x8035a049fe6381cce63700020d080c007b645a856f545b29,
                0x206000247bf6db97c69705408500057389e1b3e74cd2fa])))
            (.node
              (.leaf 4224 (packHex 0 [
                0x140000000000,
                0xb48a9b495b707da532ba1bfa264807290a8ebe1224000000,
                0x1ee28ad314f7f19ec4c7e4f74478568042b13204000,
                0x81d0ad66f79ff99b4753df847041601a54a38,
                0x7bf2c8debb4eadc98e8fa018a00532a3060a60f559ba31d4,
                0x9ddd82009400106a285001a80fa41ba05c1b96000019e102,
                0x800415a0d50118af44fd0000288614012063aeaa3d90f0cc,
                0xd020a00182da9547ea8fffb0c08a000468ee7dace6f741e6]))
              (.leaf 4225 0))))))

/-- Kernel-checked Algorithm 1 certificate for `4162 ≤ b ≤ 4225`. -/
theorem certChunk_065_ok : ∃ node : CertNode, verifyNode node 4162 4225 = true :=
  ⟨certChunk_065, by decide⟩

end Papers.arxiv_2406_06191
