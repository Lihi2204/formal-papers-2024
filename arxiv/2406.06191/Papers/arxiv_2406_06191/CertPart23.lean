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
# Algorithm 1 Kernel-Checked Certificate Part 23 (`4994 ≤ b ≤ 5249`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`4994 ≤ b ≤ 5249`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_078 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4994 (packHex 0 [
                0x80000000000126,
                0xfdf0bb776588022d5dc003a2e03d383b721900d074429223,
                0x2c45a129c4806400153b8c0809aeab4e6fb3004ad3980003,
                0xc830400025c4e90f75b75c12c084000706fe9697dc39dda6]))
              (.leaf 4995 (packHex 0 [
                0x20,
                0xbe44f0a31b88df4ec00036c201000247d6f61c273bd3d2])))
            (.node
              (.leaf 4996 0xb95e90a910ab817dc)
              (.leaf 4997 (packHex 0 [
                0x180000000000511ed21a4f040,
                0xfe3171b8dafd8e614fc19287040300049a9ba3e9a063cf3a]))))
          (.node
            (.node
              (.leaf 4998 (packHex 0 [
                0x3000000000016eab85b0c88f1b87d3e80,
                0xe9a31f42f083cd410804237e6ba5c00bf47d91f001f0004d,
                0x14502000155ef185cf1e1df98103000247902109946fde90]))
              (.leaf 4999 0x120f41c19fc7e796f8))
            (.node
              (.leaf 5000 (packHex 0 [
                0x40,
                0x2896bc4654b39ec37000065a2030002ce81e393469e4354]))
              (.leaf 5001 0x265478afe14dee526))))
        (.node
          (.node
            (.node
              (.leaf 5002 (packHex 0 [
                0x600000000000001e1d516ed9e3bcd,
                0x9ee80e7216c16e00b8618e08008f95185b1feadd95e00010,
                0x4404002c4e1938cba46e82bc083000f685a826cc0de4b70]))
              (.leaf 5003 (packHex 0 [
                0x800000000000004442caf1b1,
                0xfc6c136da887848042801b1c238100027a0b36f1de5712f2])))
            (.node
              (.leaf 5004 (packHex 0 [
                0x2000000000000003dbb9c0,
                0x27de7258d5dbe7703260110ae30200057478e0dca0500d76]))
              (.leaf 5005 (packHex 0 [
                0x60,
                0x6f6ada94cf6632ffbc00043420500030f06f10cc2a20ff2]))))
          (.node
            (.node
              (.leaf 5006 0x4f0f950954f893174)
              (.leaf 5007 (packHex 0 [
                0x1376ee,
                0x5f5d66ee01c97a201680047802810004f2fd54d8235c4eae])))
            (.node
              (.leaf 5008 (packHex 0 [
                0x1000000000000000de99fa,
                0xde19adf9d4e29b303d4017a7e3010003702c4159adb8286e]))
              (.leaf 5009 0x2acf8e4465bc4b46b2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5010 (packHex 0 [
                0x6000000000000161a7008e57e7b10,
                0x592b04c61d02000142f90e080229927bd099edc37b380017,
                0x4440200008f3e504e1a6847b808300058511911910a55af2]))
              (.leaf 5011 (packHex 0 [
                0x10000000000000008d85a0,
                0x3984e389ca32c810218008a723010002ef0b1e853d4bf00c])))
            (.node
              (.leaf 5012 (packHex 0 [
                0x300000000000430f92a233cf45221fcb8,
                0xc7811a6251028e744804141171a2d604f5da3be401a8003b,
                0x28502001681ba56e03d16855c10300084751b42bedb387a6]))
              (.leaf 5013 (packHex 0 [
                0x200000,
                0x134cf7bbbefa6e7119957f8b11814dc0fb0e87020,
                0xe03bfcc1f23482ce400016018200025e918287a90a21d4]))))
          (.node
            (.node
              (.leaf 5014 0x2bcb1a2d984181256)
              (.leaf 5015 (packHex 0 [
                0xa0000000000054e85535f7fe8d4e6d,
                0xb11773e2b838a0343501010000000000000001f262173aa2,
                0x7420e2ccfc40940028ee8c0c00dd0c08bb450de9b4080010,
                0xc40600370c870f76d2d882a0105002fc3dd5f7729dd0f32])))
            (.node
              (.leaf 5016 (packHex 0 [
                0x60000000000001331ae80efc4f74f,
                0x1d91dae616015d80ab140e0800efa0e6625d5cfa0208000f,
                0x3c40400213c5426b4072e81c40830005ba5cf6b82548a23e]))
              (.leaf 5017 (packHex 0 [
                0x8000000000015e3ed509f621,
                0x2e7b7942e3368cf120a138ae24010002ac06a30274d06ab0])))))
        (.node
          (.node
            (.node
              (.leaf 5018 (packHex 0 [
                0x80000000000000003ae0f7f2645a8246f764e032400ab,
                0xec606004f69e1d027bf2d80901050003f415efc9ce1d765e]))
              (.leaf 5019 (packHex 0 [
                0x20,
                0x1364af51cefe4135800005ae2010006f3871dc3c3612650])))
            (.node
              (.leaf 5020 (packHex 0 [
                0x114343,
                0xf06e11401fff5b200f400256a2810002f6f52885d1d11768]))
              (.leaf 5021 0x100048b0bd61b885fe376)))
          (.node
            (.node
              (.leaf 5022 (packHex 0 [
                0x140000000000,
                0x9088b62ce4e404eba2fcf8f0bc880d39127c2d2020000000,
                0x2817f4a18eff4f4647f8cd81e900bc4a18181ccb5,
                0xde66c8ad930c170003be880c010c9dfa82efa39481880001,
                0x303040003729a6bedcf3e7bcc085000203e974998abab182]))
              (.leaf 5023 0x36f16b84a42e1580c))
            (.node
              (.leaf 5024 (packHex 0 [
                0x40,
                0x12b962e6a819be306c0008082030002ba3f87d0eef066b8]))
              (.leaf 5025 (packHex 0 [
                0x20,
                0x32976fe2e946561b800009a02010005497396d795d1efd8])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5026 (packHex 0 [
                0x20,
                0xb6ade9f040e4274824000c0e2010003d85776408d8a8c1e]))
              (.leaf 5027 (packHex 0 [
                0x20,
                0xcf3fbd375fbe0495c4000d46201000305a6ec4032ddc0ce])))
            (.node
              (.leaf 5028 (packHex 0 [
                0xc000000000000002c04adee879,
                0xa94a43a5040a2802fd90c0800c667a158b516e848b80006,
                0x8040400075ecdf0a9b0fc32e808300046c6fa76588d5e362]))
              (.leaf 5029 0x10009488403f3d6e596c2)))
          (.node
            (.node
              (.leaf 5030 (packHex 0 [
                0x100000000000000424f545,
                0x4d6ee73a231e14f03a8015edc30100028502bfa4b20a0e46]))
              (.leaf 5031 (packHex 0 [
                0x200000,
                0x6cbacc53144b0d65c85c7bb0ca0d54076fd07020,
                0x8fa8de2e9ad28fb340000f2182009978a25786532fa4ce])))
            (.node
              (.leaf 5032 (packHex 0 [
                0x40,
                0x1a44fe7541fd0f04f10000388203000411098088f8fa8f0a]))
              (.leaf 5033 (packHex 0 [
                0x80000000000010646dd0e3b8,
                0x1df2c7f7b7c387307f204fc663810004ee19b8e6d0f95cee])))))
        (.node
          (.node
            (.node
              (.leaf 5034 (packHex 0 [
                0x80000000000811827e326df9,
                0xbbc95891292d91a1bca282866401002c55b95e282c6be480]))
              (.leaf 5035 (packHex 0 [
                0x100bb0,
                0x34dda24e98c173e00960010ba2810002d2ea9adbccb28134])))
            (.node
              (.leaf 5036 0x1000ac3e9123b5f09fefe)
              (.leaf 5037 (packHex 0 [
                0x240000000000000111c9f9cf3cc,
                0x922aa9e9f6c0e480545e8c1800e73cbec81bf3a84a080009,
                0x8040c003856f1f90b513994c008b001075873b40b496a3f4]))))
          (.node
            (.node
              (.leaf 5038 (packHex 0 [
                0x10b267,
                0x237a6d36e68c07a01020029242810002b3a23afe266174b0]))
              (.leaf 5039 (packHex 0 [
                0x140000,
                0x10ccb51316e813db61c02feb12462086408aabe2020,
                0x8c3278ba1c0546efb206081540066b6181,
                0x8062736903726d5bf6ac00026088080003d2d2aec07b6a7c,
                0xc8204000195d58e5186142ce8085000388ab5738884faaee])))
            (.node
              (.leaf 5040 (packHex 0 [
                0x24000000000002f692bbcdab,
                0xf527d3176ba59c4f863b0546632040000000000000116a53,
                0xb214894fc6701741f84e04a00205ae387000000000000000,
                0x51ba251f66f619e693ad701b600633a3060439d351d7ceb9,
                0xb27ca800a2001304285001b5e871b8820f313020001d2102,
                0x8002c1fda13c9240a8a100002c8614002f132926cb3b6173,
                0x6820a00146582ffba590fe8e008900030c95c63cd336fa2c]))
              (.leaf 5041 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5042 (packHex 0 [
                0xa00000000004b4687d,
                0x6c6b7fbd8d02febd9d528643286e1b709100000000000000,
                0x2d6fd143f227e6d8e41c8961381280081720e180b9b48260,
                0x18ada0d44200288004c10a140017adf3f745498d44c80001,
                0x6430a001af8bb76081495765c08a000b97eeca1dd42080f8]))
              (.leaf 5043 (packHex 0 [
                0xa000000000005c771d50f10b38d5a2,
                0x2540d263104328455f510100000000000000092cc4aededd,
                0x64d58a1e8f40aa0033600c0c023f3ba1ad15528fe8500013,
                0x4406001e8a9acecd1f27423410500034a87927ca5be35a0])))
            (.node
              (.leaf 5044 0x10002557a48898b27220e)
              (.leaf 5045 (packHex 0 [
                0xc0,
                0xf34bdc1f0802180a180004c020b0002dea3026968e65246]))))
          (.node
            (.node
              (.leaf 5046 (packHex 0 [
                0x10e5bb,
                0x1b8d97608581e601040029c0281004e3faf159212408240]))
              (.leaf 5047 (packHex 0 [
                0x20,
                0x1d179c14c8d3bd9d480005942010003b4065f31973e289c])))
            (.node
              (.leaf 5048 (packHex 0 [
                0x20,
                0xc03a80c16762da59c0004b2201000211696174a8dc034e]))
              (.leaf 5049 (packHex 0 [
                0x8000000000000049bb9c25d6,
                0xd900de86acdd86706ce03da14381000682d247cb683bce86])))))
        (.node
          (.node
            (.node
              (.leaf 5050 0x1000288491e156030666a)
              (.leaf 5051 0x2ffda14d2722f6c08))
            (.node
              (.leaf 5052 (packHex 0 [
                0xc000000000000011025c2ec25f,
                0xfef80c59acc0c78043178c080042bc8f8b5bda5630080008,
                0x284040005a5054e998776746c08300068a014493f36cec3e]))
              (.leaf 5053 (packHex 0 [
                0x14784d,
                0x6b5fb910e903a8a01600044b4281000271e6dcbd168ab7d8]))))
          (.node
            (.node
              (.leaf 5054 (packHex 0 [
                0x10000000000000001abe4f,
                0xdd8c120c5f32cfd017e004ed028100033e9f1252929f873c]))
              (.leaf 5055 (packHex 0 [
                0x4000000000000002540c3582dfb0adc44fd66060401f9,
                0xb8602000b9c9a1cf5763d7d041020004b91a9b276fb09af8])))
            (.node
              (.leaf 5056 (packHex 0 [
                0x80000000000000,
                0x4665c0d2ad7d6c495e1b4ce16416600b1d48e0c3c9126aa5,
                0x1e31dbf3cf802f0006088a08003f7f55112cc4f4efd80001,
                0xa0304000c15e8718958e18438084009a0c2ea62323bd6a80]))
              (.leaf 5057 (packHex 0 [
                0x400000000000000027ff952a5571d6fd87126037c00cb,
                0x98602003f44c7eb4b846eb5501020002409756521656efd8])))))))

/-- Kernel-checked Algorithm 1 certificate for `4994 ≤ b ≤ 5057`. -/
theorem certChunk_078_ok : ∃ node : CertNode, verifyNode node 4994 5057 = true :=
  ⟨certChunk_078, by decide⟩

private def certChunk_079 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5058 (packHex 0 [
                0x200000,
                0x161841230fbd68ccac12f730a0098c0445f07020,
                0x5882e19519e40c3c5c0000b61820003ad016ef293c46e42]))
              (.leaf 5059 0x13af7324508d7791f8))
            (.node
              (.leaf 5060 (packHex 0 [
                0xc00000000000009f8b3a0bab14,
                0xd01e124efc0f98061930c080050632621c3c9bd8e28000a,
                0x784040069aec441e20a3b58040830007d589ac21dbc0d1a6]))
              (.leaf 5061 0x20002c59c7e436ca1cf1e)))
          (.node
            (.node
              (.leaf 5062 0x6afc72f334ae09c94)
              (.leaf 5063 (packHex 0 [
                0x140000,
                0x1b2cafc01bd48b946f609ce0546f09f30b81ab2020,
                0x24484be4d15f5ff418b5dd81850080d4181,
                0x804464c57d2db11a532f0002d10808002dc65df739e251a2,
                0x282040010645c9bbca14f6d3408500030c0e25c952eb43fe])))
            (.node
              (.leaf 5064 (packHex 0 [
                0x200000,
                0x460ab36c55fc3b9b5771bcb0ce0d9807afec7020,
                0x14d3dfd9600b17e78c0000f61820002f61c7fa47ca26ee6]))
              (.leaf 5065 0xa19ee365c32600f02))))
        (.node
          (.node
            (.node
              (.leaf 5066 (packHex 0 [
                0x300000000000c5d29a91d35a896a30c50,
                0xdd6521c345848b03480434f1461b115fdf0d800c02140056,
                0xbc5020024a83944f9c8bee634103000377d573e613ae6230]))
              (.leaf 5067 (packHex 0 [
                0x800000000002537b9632c0eaf9742a,
                0x2784c2e3a45540673f4100c000000000000000818da49815,
                0x6adba45311408000201a8c08000d48f4d85000d608b80004,
                0xfc304000fd8489b6836c137dc08400035cd181ba722cd882])))
            (.node
              (.leaf 5068 (packHex 0 [
                0x10000000000000edca1ea3d0b,
                0x82057669cf0d86c073e04464a382000395e7579ec683e08e]))
              (.leaf 5069 (packHex 0 [
                0x3000000000000a1df82ff87c57f3ac7d0,
                0xbe651261654119390804070a07d1a6db80c9f0fc012c0021,
                0xa85020019ba8016d1b15eb73c10300067a8555d3260ef220]))))
          (.node
            (.node
              (.leaf 5070 (packHex 0 [
                0x4000000000000001c56f55f0108dc30918c0a058401b5,
                0xe4602002af0c2f21f037c9e941020003c145b781b9ced862]))
              (.leaf 5071 (packHex 0 [
                0xc00000000000003b06cf51012d,
                0x3ceaa09172c0db004e6b0c0800489e5af29f5c6961f80009,
                0xc404000500f8c04f9c0e0aa8083000546ca6b595637b6ea])))
            (.node
              (.leaf 5072 (packHex 0 [
                0x20,
                0x2a88db45e6f4bafe640007762010002c48ad5da041dccee]))
              (.leaf 5073 (packHex 0 [
                0xa00000000000061bf78e714dfd3da2,
                0xb686df620825e81ac3e8e1000000000000000062dd4d9487,
                0x9b14bcad83406b8017f98c0c002ced92fa0454bf0468000a,
                0xbc4060076ae33e6be2c065b9c105001c688bd31da00e4286]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5074 0x510c2a5efd6c3ffe0)
              (.leaf 5075 (packHex 0 [
                0x60000000000002402cb31f09c5992,
                0xd6db841a1dc218815cee8e0801cf98ea721e241efe780018,
                0x7c402001fc8f9d8bd033412c41030005a4f2286a7bfa8306])))
            (.node
              (.leaf 5076 (packHex 0 [
                0x3000000000005c6177792be86a319e6e2,
                0xc12d1ce2a10327ce8804125fe9c6275988d36ba001cc0044,
                0x4502003b1fd636b82c0a0e6410302ce227e004902265a4a]))
              (.leaf 5077 0x100029466938284ce68ba)))
          (.node
            (.node
              (.leaf 5078 (packHex 0 [
                0x10000000000000033b0163,
                0x1aa6dc885f2dd6f03ee018b1e30100027cd52b9f02b96cae]))
              (.leaf 5079 0x6b09a7a8c83045bce))
            (.node
              (.leaf 5080 (packHex 0 [
                0x20,
                0x9a8ea8d5609fe387780009e8201000fa63717eeebbae1de]))
              (.leaf 5081 (packHex 0 [
                0x20000000000000001c44a4,
                0x3cb360c8da60bad020400821230200033c3262809806bc50])))))
        (.node
          (.node
            (.node
              (.leaf 5082 (packHex 0 [
                0x4ba472f22b64243da8e2c023c0061,
                0x9c50201141e563f7603041a9c10200032508605a47a92d26]))
              (.leaf 5083 (packHex 0 [
                0x20,
                0x2cf69a507ea47daf8c0007f82010004cce679ea3b562822])))
            (.node
              (.leaf 5084 (packHex 0 [
                0x80000000000007,
                0xf36f318612ef6ab369843e62642f8026f0b900d4982f020d,
                0x5c1fa349658052800f728a08016877fb9ccff8d180b80003,
                0x103040002885e339a76d394a40840002865592daa462b0b2]))
              (.leaf 5085 (packHex 0 [
                0x30000000000000001d4569,
                0xec7ed486f381e3f019e0059f03040002d1c96daf38850892]))))
          (.node
            (.node
              (.leaf 5086 0x16b1089628af28c05e)
              (.leaf 5087 (packHex 0 [
                0x8000000000004f3c560ca6e0,
                0xa4f571deb68a8a70d640be4dc40100074e0a4d829f96dd48])))
            (.node
              (.leaf 5088 (packHex 0 [
                0x100000000000007,
                0xc78a7506f3b47d05aa9fdd61f423a0181ca8e19200e09867,
                0xe8229623410042800ac88a14005240a5f776f019b7680002,
                0x6830a00129d0fd26f3aaef9fc08901903a56b1d680151cca]))
              (.leaf 5089 (packHex 0 [
                0x1000000000000001e62177,
                0x1922111b006bc67037e0145043010016d3409a6f131055aa])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5090 (packHex 0 [
                0x40,
                0x2224ab7a48834a1b980003e42030007cee87c098a174be6]))
              (.leaf 5091 0xc8f0b6b76242bd024))
            (.node
              (.leaf 5092 (packHex 0 [
                0x80000000000000d61f4ed6ac,
                0xd8f9913da2b857056a02a23438100021bb497c5e6bdd5f6]))
              (.leaf 5093 0x20003195039b2dce919fe)))
          (.node
            (.node
              (.leaf 5094 (packHex 0 [
                0x4000000000000009caea8fea9c0e93043d2d606d40271,
                0x206020004f460067746ee6080102000228706e1bf286f372]))
              (.leaf 5095 (packHex 0 [
                0x3000000000003e4fadd1f6a206c7f93ca,
                0xbfd31561bbc1937fc80407755214d6e4de2de900015c002a,
                0xd05020015ac42dfeb1b6eba24103002207242b10530259f6])))
            (.node
              (.leaf 5096 (packHex 0 [
                0x40000000000000022bc3559ccb7955ea9d726057001ab,
                0xa060200dce2ba10a95ae0666410200027b92e9c8422d7bae]))
              (.leaf 5097 0x42591adcf16a18a98))))
        (.node
          (.node
            (.node
              (.leaf 5098 (packHex 0 [
                0xc00000000000001b2de2317275003,
                0x97af719212c11a8078010e10002bea203ca516b07518000c,
                0x4408001f03e832f106e3a87008700021d1ba8005189eb74]))
              (.leaf 5099 (packHex 0 [
                0x200000,
                0x7c02cf67dcd7b62d0c4c7de3811ec2df43a80648020,
                0xed9e7e3c4a9a027580002a6182002380b202414a218e36])))
            (.node
              (.leaf 5100 (packHex 0 [
                0xa000000000006cfd7b7dc569c8f3c6,
                0x66da77630c42804442d90100000000000000012408bab332,
                0x1b6a9c48a240a88032b28c0c02a1519c7a255dbcdcf80012,
                0xd0404000dfe1c676969eec244105000418dd8c2a441dccb4]))
              (.leaf 5101 0x10008ed99725b60c0c9e2)))
          (.node
            (.node
              (.leaf 5102 (packHex 0 [
                0x6000000000000027caaffb567d747,
                0x68d00bfe12c1178075ae8e0800f75f87fb1f85f6b9d8000b,
                0xdc40400377700cd2a5b04b2e00830002654ec2c395e5a32e]))
              (.leaf 5103 (packHex 0 [
                0x20,
                0x17f4165f601efff0740003ce2010003f3c9caaa67354a4e])))
            (.node
              (.leaf 5104 (packHex 0 [
                0x100000000000000015f456,
                0x7d13740e1280bb5018800523430100022319d0c40a6c0570]))
              (.leaf 5105 (packHex 0 [
                0x485066683898f97bb258c02bc0088,
                0x20502000ceca93232758921cc10200110413634adb328a32]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5106 (packHex 0 [
                0x30000000000021c0d3e3fddd867fe851f,
                0xf739188218c22a42c8040ed61782b9cf4c379c54018c0034,
                0xe450200295fa378db74cf553c103000b09511f9823f9f00e]))
              (.leaf 5107 (packHex 0 [
                0x200000,
                0x17fc0ed2e68c22cf196247f09208640370c07020,
                0x11de556220ba431d8c0000a4182000d560c97a4846f3ab4])))
            (.node
              (.leaf 5108 0x100080ffb4e2bc2c0fd7e)
              (.leaf 5109 (packHex 0 [
                0xa000000000000250f61429d0c180a6,
                0x48d37f223029d81f8588e100000000000000024379d4419a,
                0x31cb320fb5c074001b520c0c002e25f3e0ede8ef3d18000b,
                0xd440600792ad22579c2b3bba8105000629d0318941392180]))))
          (.node
            (.node
              (.leaf 5110 (packHex 0 [
                0x20,
                0x1ace28af467bc28178000666201000dc98246082ab01896]))
              (.leaf 5111 (packHex 0 [
                0x20,
                0xbee1a74599b4226264000cd6201000e5ecbbcec410b0b82])))
            (.node
              (.leaf 5112 (packHex 0 [
                0x20000000000007fb1ee8f941e5e6e3819e848c5,
                0x707140686cf203800000000000007d0a0c527220f9e538d0,
                0x6d84d049001fb30386000000000000000163e2f432f3bf0a,
                0x30369f0178004cfa28500e47f61dfeeff023c840005d7102,
                0x199b31330dd2fb0b20000710610004a2c164806dc901f,
                0xa820800136ff56bede1aaf31408800027fba72115bffa4d8]))
              (.leaf 5113 0x34d3e592a7b562496))))
        (.node
          (.node
            (.node
              (.leaf 5114 0x10005128f2abd45f3a622)
              (.leaf 5115 (packHex 0 [
                0xa000000000002fe4051ffb8fa956aa,
                0xa7f35ba278317829ac910100000000000000010d8c6d2eaf,
                0x42d30db9da40850022288c0c0062cc22d82ab1d54f98000d,
                0xfc406002edc917739e5d91698105001952ea06f65f514ddc])))
            (.node
              (.leaf 5116 0x9e24697cb11c6bc7ca)
              (.leaf 5117 (packHex 0 [
                0x600000,
                0xa367266b3a353fd8ec59d8d0d60e680876cc7080,
                0x34275696ab230c23d8000102187003f0c78d48ef0c8ed50]))))
          (.node
            (.node
              (.leaf 5118 (packHex 0 [
                0x8000000000029df4e43ad847,
                0x82563702310e8d9135615f372401000317ef9af42e23c34a]))
              (.leaf 5119 0x1f1de38382b9a5d3e8))
            (.node
              (.leaf 5120 (packHex 0 [
                0x400000,
                0x2d48f5814854d8812190f530318e223823ce108040,
                0x1b5aca5a408f19354c000212184000389057757772b0bb0]))
              (.leaf 5121 0x81b4467490b44474a))))))

/-- Kernel-checked Algorithm 1 certificate for `5058 ≤ b ≤ 5121`. -/
theorem certChunk_079_ok : ∃ node : CertNode, verifyNode node 5058 5121 = true :=
  ⟨certChunk_079, by decide⟩

private def certChunk_080 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5122 (packHex 0 [
                0x2000000000000000585e0d,
                0xd2ccafedd2399b70248009f8430200034b734717939bd582]))
              (.leaf 5123 (packHex 0 [
                0x30000000000060f0bd70900a5a693b2cf,
                0xf299196233025824c804069083c0d046fadfbb9001980037,
                0xc4502001184c0c550ab4553bc1030003df26b82457138c5e])))
            (.node
              (.leaf 5124 (packHex 0 [
                0x200000,
                0x343e899c817966bcf5bdafd0e60fe409f92c7020,
                0xd08c5629e141a8ea400011818200027b2d58994ca2c794]))
              (.leaf 5125 0x2000bf0d4d73d17520252)))
          (.node
            (.node
              (.leaf 5126 (packHex 0 [
                0x80000000000016c91d698077,
                0xa0bd1afc1a5e876083e054d86381000405bab9812e0b679a]))
              (.leaf 5127 (packHex 0 [
                0x20,
                0x5695ba716559f215ac000ad6201000f2e8d42c00d9d603a])))
            (.node
              (.leaf 5128 (packHex 0 [
                0x200000,
                0x4044000515e4f775f7ff43f2715e1c881a6e448020,
                0x1725f80f4f89ed8f200001c81820006020d0fdbeacd9216]))
              (.leaf 5129 0x67548c468aff1bec2))))
        (.node
          (.node
            (.node
              (.leaf 5130 (packHex 0 [
                0x40000000000000003e428d381b58eb36fcfbe04280112,
                0x80602005952014109cfce71a810200042777fefe48196fde]))
              (.leaf 5131 (packHex 0 [
                0x20,
                0x396a6e77457e1858dc00078620100085e2a80a826b1ab94])))
            (.node
              (.leaf 5132 0x10002aaa5061653cb4c66)
              (.leaf 5133 (packHex 0 [
                0x8000000000000f,
                0x2e4935143bc0155ff9b35e627430f028f3d900cdc228bafc,
                0xf44413925b00548010098a080005977a19b8943f08200003,
                0x203040002b3fb65ae793b88a00840002121020599c4431ea]))))
          (.node
            (.node
              (.leaf 5134 (packHex 0 [
                0x1089df,
                0xa8420a2036dbf0401040029c628100073260599c4701bfd6]))
              (.leaf 5135 (packHex 0 [
                0x80000000000000,
                0x20c7aacf9f9b6f3ff8144761281138072f00e0c0846cff3a,
                0xa6ea2070fd80268004588a0800a41bc971185c9511080001,
                0x50304000c02b4aa1b2102d1dc0840003ccd2a3cf76c4196c])))
            (.node
              (.leaf 5136 (packHex 0 [
                0x1000000000017112c3460968fc8de80d13a6aa4546c,
                0xb09ac80901c0000000000000e9c6134328f5d6c93264c6c3,
                0xa040a0290371c300000000000000154ece64121ba58cd14f,
                0x4481330056f018288482c0c8a4f0acffd7d005b000b84142,
                0x155a3df2d62436b1340000c30810007f9d1703340b4661,
                0x882080016b62bbbf35e3471f408800034e155d2e75cb23ca]))
              (.leaf 5137 0x337ecbf16a3e200770)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5138 (packHex 0 [
                0x6000000000000100d4839b57155af,
                0xaad996fe18419200d7b20e0800fcb9a6b3b2a6650e300011,
                0xc040200029f467154357b951c08300066f57a2ef58383aa0]))
              (.leaf 5139 (packHex 0 [
                0x80000000000157643e0e2159,
                0x759239e0aff78ea15801a2f344010003cf3b12151f02587c])))
            (.node
              (.leaf 5140 0x100077610a8e7db71da8e)
              (.leaf 5141 (packHex 0 [
                0x307d60,
                0x2008fcf5e971cde00c6001a5c28400030c239f924deba628]))))
          (.node
            (.node
              (.leaf 5142 (packHex 0 [
                0x800000000000001f90e17535,
                0xbece424f1c7184a045201cf30381000417eac12719ab3324]))
              (.leaf 5143 (packHex 0 [
                0x101629,
                0x30f0606c91ed0c6009e00122628100025c71fe1aaa90514a])))
            (.node
              (.leaf 5144 (packHex 0 [
                0x20,
                0x42f67ba7ae298a0e5400037a20100099fa138d53c7ead9a]))
              (.leaf 5145 (packHex 0 [
                0x1099d1,
                0x3e37853d352600ca001b74281000407b54c628035a21e])))))
        (.node
          (.node
            (.node
              (.leaf 5146 0x31584f76daa9cdb8c)
              (.leaf 5147 0x47c1309280a6bbc8e))
            (.node
              (.leaf 5148 (packHex 0 [
                0x1c000000000006c8331cea5a5c0672b48c5a7c4,
                0xd860d0507022030000000000000022ffa273ba54010dee81,
                0x9f81b3009adc1828d5675139424a6185a99007a0012a2142,
                0x2934a6f4858a58bb0200011e8810000352b5adb9cab6b1,
                0x40208000770ee3728152a2c780870002da4e14c5c581bbc4]))
              (.leaf 5149 0x8c44da7af94216d192)))
          (.node
            (.node
              (.leaf 5150 (packHex 0 [
                0x200000,
                0x14d439f4b1cb21612277d50851ae26342b04a48020,
                0xac466340a2372073400024618200076342359ab81e6bb6]))
              (.leaf 5151 (packHex 0 [
                0x200000,
                0xd0dea9cdfb68d086966953910012640cb7c87020,
                0x7d9c46c4512e6548800013c182000cf5647a747d5a0b78])))
            (.node
              (.leaf 5152 (packHex 0 [
                0x180000000000000142dba64bd72,
                0xe65bdf895640fa80620f8c10001ecf55f62e0efbb958000a,
                0x7c4080049a81bf8829ce6aaf40870003acaced728fe4e0b4]))
              (.leaf 5153 0x2a2a03d3351473c4c))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5154 (packHex 0 [
                0x800000000001e082da8dd517,
                0x1482df6fba5d8de13e417003a4010008275807fbc0c246be]))
              (.leaf 5155 0x304f741de2442d89e))
            (.node
              (.leaf 5156 0x10005665c2a7af525fcd2)
              (.leaf 5157 (packHex 0 [
                0x200000,
                0x16bd2996fff8a1b7cc75acf0a00998044ed47020,
                0x8563e07d5426fbb9040000b818200095a424c17d262eaa2]))))
          (.node
            (.node
              (.leaf 5158 0x3263885f01038bcb2)
              (.leaf 5159 (packHex 0 [
                0x60000000000008eb3a7367aa5e170,
                0x705c21761e8228816e5f0e080237ec06c52a18b84fe80019,
                0x4440200088bf2ca2af36ddb6c10300033d189225f40258d8])))
            (.node
              (.leaf 5160 (packHex 0 [
                0xe00000000001db6324e6d357f9293270c9a263a8558867d,
                0x4590180000000000000de62e7142979d19b76d19242c82c4,
                0x15d1d1c28b26f7c754af7149805600b70024ae142005171,
                0x682bd05afe40e90001ed081000764425dce6fcd2db780001,
                0x9c30600020973809aebcca9900870004386e6db235ae4858]))
              (.leaf 5161 0x3e68f1c0816ca77ce))))
        (.node
          (.node
            (.node
              (.leaf 5162 (packHex 0 [
                0x80000000000000057e7627c00d1ed2b17791e062c0210,
                0x9860600a2e065050d7289737c105000bad2e4a9bc713be6a]))
              (.leaf 5163 (packHex 0 [
                0x20,
                0x79e86688a56d9ae5b8000b082010008b709a98fb32bd292])))
            (.node
              (.leaf 5164 0x2f305e2f880fdc542)
              (.leaf 5165 0x50007353e6f7ea406a006)))
          (.node
            (.node
              (.leaf 5166 (packHex 0 [
                0x180000000000,
                0x3b9a128668986d41966acbfc3903e9026d3f1c28000000,
                0x4f90b91057f13cc15b87380f4003b4c182001e3d,
                0x645229d969cd940002d4080c003987dfac62ccc000080002,
                0x28306000384bc88b7de3ab74c086000518e1f359dd6d302a]))
              (.leaf 5167 0xb4a3145bdf64b022e))
            (.node
              (.leaf 5168 (packHex 0 [
                0x180000000000,
                0x5591112e2b96159837adf5c43f04810312851c28000000,
                0x10b9539844ee53d02a5f9b811300482d182004906,
                0x409192a7fadded00034f880c00a2f48a5f9188e038f00002,
                0x6c30600141ae3719aca5aadf81060002e41d5ebaae7c5404]))
              (.leaf 5169 0x3d2ed071a526e0974)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5170 (packHex 0 [
                0x100000000000000031ebfa,
                0xd30dafd49d1071101e600758c3010002626f88791ce1e242]))
              (.leaf 5171 0x30e6004f3288f6178))
            (.node
              (.leaf 5172 (packHex 0 [
                0xc00000000000045,
                0xdd28d8b49f977d09c7584e28432e82bb9490140000000000,
                0x7019f9d173e32c0b1c370c0b7003a520c102655823f1,
                0x5d38f287e600290004dc8a0c000f40b37d10890233380003,
                0x3c3060008816fe896ce89328c10600498d42aa5635b4bc40]))
              (.leaf 5173 0x10002747c3ba9a8f53d5c)))
          (.node
            (.node
              (.leaf 5174 (packHex 0 [
                0x80000000000007a8720da4be,
                0x682f1ba47d2387a08ac05c4a0381000797d52e2f208c9890]))
              (.leaf 5175 (packHex 0 [
                0xc000000000007c7,
                0xdcea9a5f67a7d4225bcdfe33847e84dc4d10140000000000,
                0x3909ee3b0a29185d6ec69b40f4805e3c8c100ddc4575c,
                0xfc1eb3a5a300340007230a0c003dd0e0ef769a4644180004,
                0x50306002831e083affa2a22e4106000240078879d4fb75f6])))
            (.node
              (.leaf 5176 (packHex 0 [
                0x6000000000009e35f9,
                0xc8b07bbe662ada66111c8296c31389080a0000000000000,
                0x1cd242cc765bdf74ef47a861281130072b10e104d47a61de,
                0x68b0556d6100390008598a0c017bd7699fbd5c8e6c100004,
                0xdc30600b89382130c99b16040106000261ec29daa92aed5a]))
              (.leaf 5177 0x2f39d4a48c163bb5c))))
        (.node
          (.node
            (.node
              (.leaf 5178 (packHex 0 [
                0x600000000003bcf952,
                0x840aa3ca0d856211f0b2483a8457883880a0000000000002,
                0x7e4bb7f22486c8415ef24de16c16f00b94c8e10c0ef0152e,
                0x6ea90d2fc20047800c420a0c0076c8c038c7b32839a00006,
                0x7c4060028c7ef6f2523704134106030855f342eab729a542]))
              (.leaf 5179 0x233444381dbbad7a2))
            (.node
              (.leaf 5180 (packHex 0 [
                0x1400000000000022ac2200bfd6ebde6,
                0x9dc0fe1e8226816c4f8e200000000000000004bb32ee283,
                0x9cc2aaa31fc06380150d0c18012c172c7857b3add5300009,
                0xb840c0037be881d2c33b6405010b00052fa378ddb502607c]))
              (.leaf 5181 (packHex 0 [
                0xa000000000000ac3b15aea6053fa8f,
                0xe26394e2582de024c8510100000000000000009f288b2cd8,
                0x215e1330c4c07d001ee58c0c001ffdd97bedd7c2e2f0000c,
                0xf8406000cbbc453bc91f7e7dc105000a7b4133920dbf6e48]))))
          (.node
            (.node
              (.leaf 5182 (packHex 0 [
                0x140000,
                0x712e12a7058d5a182ced6995c64089b0909d52020,
                0x58a825cdd572aeec9bc3f815a006a1e181,
                0x802b8b2ae7fde48a30c700026e880c01043a17a08cbc0150,
                0xa82060028f3886216afa53fc80850014befbc7de0d914a3a]))
              (.leaf 5183 (packHex 0 [
                0x24000000000006d4d46f1935,
                0x9eb2afb2d6c2ac50865f0579b520400000000000001513fc,
                0x1257cc42c4c19f1a284f04b60216dc387000000000000000,
                0x6e7b8678704f092cf12e701be00660a30607306f828802b6,
                0xc486ba00a400137828500b1322e6e7c2f4f82e60001db102,
                0x8003759178be51ef45c300002d061401ec464ce7fc254b23,
                0x9020a00692520c4ec175de850089000230b7abea5c3897a8])))
            (.node
              (.leaf 5184 0)
              (.leaf 5185 (packHex 0 [
                0x100000000000000,
                0x40f1de9cc6f1327771be27e13c12d8085bd8e18115c1b155,
                0xc53dde486300290004de0a14000a40171f5bed204fc80001,
                0x6830a001ae27c1b7a5186c3040890003ae4e15cdbabd7fa0])))))))

/-- Kernel-checked Algorithm 1 certificate for `5122 ≤ b ≤ 5185`. -/
theorem certChunk_080_ok : ∃ node : CertNode, verifyNode node 5122 5185 = true :=
  ⟨certChunk_080, by decide⟩

private def certChunk_081 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5186 (packHex 0 [
                0xa000000000004d244b931e81a0bc7d,
                0xecb00232044e0485831010000000000000001cb7801471c,
                0x32093d6a38c0ad0035148c0c00e3d570a41264dc60580013,
                0x78406009afb4b020aca47f300105000292a8bae4e5dc43c0]))
              (.leaf 5187 (packHex 0 [
                0xa000000000000fc8c214d4c9e50e64,
                0xb03d37e2582de824cf910100000000000000009a5b884876,
                0xe2ed025c38c07d001eea8c0c004d5ecb41fb6654ad98000c,
                0xf8406000303389ba4d206b4f4105000d2c09dd4dc1084018])))
            (.node
              (.leaf 5188 (packHex 0 [
                0x14000000000008dd8226d9c273350de,
                0x687bd3a1e8227016caf8e2000000000000000081d5d21156,
                0xf95976f79fc0638015118c180166a0a2838de4aa08b00009,
                0xbc40c0013970f0aa617e0c24c10b0005f61126163d928af2]))
              (.leaf 5189 0x2001d7d533c74a105465e)))
          (.node
            (.node
              (.leaf 5190 (packHex 0 [
                0x60000000000422ced0,
                0x48744f6d27254f38a0724a3a9857b38080a0000000000000,
                0x80beea98b13fe378a45896a16c16f00b9960e1075f1d4222,
                0xe4028be3dd0048000c458a0c0009e8bca61b74ff4da80006,
                0x7c40600472bc409d49cfe027c1060004c144e1a76b1e934c]))
              (.leaf 5191 0x281cc1472f846ff68))
            (.node
              (.leaf 5192 (packHex 0 [
                0x600000000000dcc5ca,
                0x3bc348d57c89f0e4b771ca297c31590480a0000000000000,
                0x29ab0ef1e7f439c8bd175ce1281138072ed8e107b6d6247a,
                0x7051eeea26003900085d0a0c00bd6a6a3b092d5064280004,
                0xdc306004587607fa3b9bb5c441060003880339308503c6f8]))
              (.leaf 5193 (packHex 0 [
                0xc000000000007ec,
                0x29c559f569908daa3fe95a33c48084dfe810140000000000,
                0xbe56f4c7baa021805e753c0f5005e748c1067cbc8e4f,
                0xa847bb2e3800340007260a0c001bb5af129bab36fda80004,
                0x54306001b99307d439224b60c10600235e4033a3483ce41a])))))
        (.node
          (.node
            (.node
              (.leaf 5194 0x39dfce648e99d5ad2)
              (.leaf 5195 (packHex 0 [
                0x1019f9,
                0xdf2c847f4a8c7a800c4001a162810002831fca4b29e862ae])))
            (.node
              (.leaf 5196 (packHex 0 [
                0xc00000000000435,
                0x4e8c3e03eb5f3bf0c1b02e28433082be4910140000000000,
                0x202784a533231006ed83ac0b7803a800c100770f101c,
                0xeda715336380290004df8a0c005d030d1e6c5f273a580003,
                0x3c306004a01982fc76c514fbc1060005d521544156c1aaf8]))
              (.leaf 5197 0x100056b0a5c0a148fb1aa)))
          (.node
            (.node
              (.leaf 5198 (packHex 0 [
                0x20,
                0x254715c74138bd8a1c0008a62010004cd4359bdac837684]))
              (.leaf 5199 (packHex 0 [
                0x1000000000000000553857,
                0xe2db795a67c6cd501a8005d8e30100025a1b3282da0c20ce])))
            (.node
              (.leaf 5200 (packHex 0 [
                0x180000000000,
                0x78a55b0af3adbf1e5076a13c3f04840316941c28000000,
                0x11b727849e5d96d35c0638113004879182009203,
                0x5ceecc5f582885000352081000f7c51f1d4af04d46f80002,
                0x6c306002878dc9b7a6433fcfc106000ca27543935857c08a]))
              (.leaf 5201 0x25756e1b93de1d040)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5202 (packHex 0 [
                0x180000000000,
                0xbf8741a74a963fa36804a3dc3903ec0270da1c28000000,
                0x12a7f8d8d3c5950451f6f80f5003b92182005a55,
                0x92ec45df95a15b0002d6880c0021500099d30484e0680002,
                0x283080025b49085575822523c0860002966145a2dfb586b6]))
              (.leaf 5203 (packHex 0 [
                0x20,
                0x16aeb7d2ee6ffcf65400068820100027f7602bd72f95a72])))
            (.node
              (.leaf 5204 (packHex 0 [
                0x40,
                0xeac93fbd423cdaae400056220300021fe9f5ad9e0c0212]))
              (.leaf 5205 (packHex 0 [
                0x33e8fd,
                0xb7aaf7a496f3ff8011a002fdc2840004f04de02d8796a2f6]))))
          (.node
            (.node
              (.leaf 5206 (packHex 0 [
                0x14b18c,
                0xba30dbf40962b660114002dd82810036c387236ef02a4dda]))
              (.leaf 5207 (packHex 0 [
                0xc0000000000000119be256a300,
                0x477fa0b5adc0d4004a798c08004260bfd3fde5b68ef00008,
                0xb8404000b89d5b5ff298cb87c0830010485dd5983968329a])))
            (.node
              (.leaf 5208 (packHex 0 [
                0xe000000000011ea,
                0xf435f05f8bbc70e9ead22e3a8560868cb990180000000000,
                0x77ec80105319b3b03576c7c2c82c7015fd11c28000000,
                0xd063ac8ed47939f8cbeb80b80024e914200362b,
                0x388e3694f9b1440001ef8810010b50cf0d57be4bd8f00001,
                0xa0308001e538b4f4602ab3e200870004215d2f12fd8e4e3c]))
              (.leaf 5209 0x2071cdbb950ab8fa4))))
        (.node
          (.node
            (.node
              (.leaf 5210 (packHex 0 [
                0x8000000000000003a44bf5c1d4f06275d0bbe04c00155,
                0x34606000c90a0a54e69e1120c105000297bef8ac41adfb92]))
              (.leaf 5211 (packHex 0 [
                0x200000,
                0x9260a1e054d733651ec5b910a009a80458747020,
                0x29e94086d228b7e9a00000b81820003c303ae3348b91d3a])))
            (.node
              (.leaf 5212 0x282770c33202f82e0)
              (.leaf 5213 (packHex 0 [
                0x6000000000000000592919,
                0x405cefd422f81e501f2007a40308000996f85a13d18019c2]))))
          (.node
            (.node
              (.leaf 5214 (packHex 0 [
                0x200000,
                0x1c254e2f9a7a579536e5b730c20ca006ccd47020,
                0x9bb76ca08be931e3440000e6182000207fc4aa52b0e6daa]))
              (.leaf 5215 (packHex 0 [
                0x103429,
                0x582ba0efd27c5ca00ca001b4e28100029aef549d26a2ef0c])))
            (.node
              (.leaf 5216 (packHex 0 [
                0x1800000000000002b6c4978fc8e,
                0xdb6a46d55fc0fc0063130c10005bde5c2bbbbff47100000a,
                0x90408002c644aeb0cbc017aa80870003aa037b2993759eac]))
              (.leaf 5217 (packHex 0 [
                0x200000,
                0x5613c7e8e513c3c1ade184d0d20dec0801f87020,
                0x16cfb1932b1244db4c0000fa18200025daf9ca9f06572da])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5218 (packHex 0 [
                0x80000000000001d67e069cb7,
                0x716033f273bc865069a03aa2e3810004ad19234f71ee9342]))
              (.leaf 5219 (packHex 0 [
                0x80000000000000,
                0x586d5f59f4aea2d2e00c3aa134120807c550e0c0432c9a74,
                0x336d6b79c0802800049b8a08002a0ad3eb26416636480001,
                0x5c304000305296906a8b5e3f40840002055414e3f0edf9f6])))
            (.node
              (.leaf 5220 (packHex 0 [
                0x1000000000045301e5e377682de0deb0b0018a610ae,
                0x3953b53921c00000000000e2e4f8115c064ad38ae4e85ac4,
                0xe061a051902203000000000000005e7eecb11f2f9080d392,
                0x2e81b6009caa1828193dc6cb17d547d4b75007a0012ce142,
                0x151ece806970911da50001208810000ea252c664704491,
                0xf8208001038f05d5d7d134eac08800b0d4a6250f1f21561c]))
              (.leaf 5221 0x10010660250a6978aec0a)))
          (.node
            (.node
              (.leaf 5222 (packHex 0 [
                0x200000,
                0x61d08eba729802c27bf2b550d40e340845647020,
                0x9ed2c74cef4d2446c0000fe1820005f51b006095177238]))
              (.leaf 5223 (packHex 0 [
                0x8000000000015632a3f39d71,
                0x66179fe8aeaf8c91156124c904010003b10b3f24754b7ec0])))
            (.node
              (.leaf 5224 0x10002d8ddfb34a50b7a3a)
              (.leaf 5225 (packHex 0 [
                0x80000000000057c10846f69594cc35,
                0x9c798362ec3ea83dd3b100c000000000000000613a2c188e,
                0x9f4314a9efc0658015d38c080043d1ad4717024f7ea00003,
                0xd8304000605187ae1876c77f008400031b9eaebaceeb7f82])))))
        (.node
          (.node
            (.node
              (.leaf 5226 (packHex 0 [
                0x101e20,
                0x2aaa60cc77895d200a200132a281000e59fd055b1b31c1a0]))
              (.leaf 5227 0x37ae05b6f2a00ae14))
            (.node
              (.leaf 5228 (packHex 0 [
                0x1000000000000004f7091620e,
                0x31103bbc753384d048a01f5ca3820002af5594167bd550b6]))
              (.leaf 5229 (packHex 0 [
                0x60,
                0xabad1651c6a7511b4400064e205000211e2fa3307826f8c]))))
          (.node
            (.node
              (.leaf 5230 0x6512f66f0697c06b6)
              (.leaf 5231 0x23c65a9e7d33af9a6))
            (.node
              (.leaf 5232 (packHex 0 [
                0x1000000000003b4065851e6d387b08d368206e4606e,
                0x209e297101c0000000000006b36ace87bee6997a63f3bfc3,
                0xa8416029c7b1c300000000000000069037c91da39e135d7e,
                0xd2813600584b182828e56d1fceb82952cb7005c000ba9142,
                0x11090b6dad80ebee9b0000c5081000bc8ac435422f4372,
                0xb0208000c5c4a5ed1577db35c088000220f32d90103fd5a6]))
              (.leaf 5233 0xcd7df237ef7e6d020)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5234 (packHex 0 [
                0x251685,
                0x1018a9971541ba4015c0043882820003622335e4b73e36de]))
              (.leaf 5235 (packHex 0 [
                0xc0000000000000236a1fe7de54,
                0xe8f5246a31c0f5005e8c8c08003932624e36d9517878000a,
                0x3c40400037c12c64b98f2f7c8083001558390327e0c41198])))
            (.node
              (.leaf 5236 (packHex 0 [
                0x100000000000000018eeb2,
                0xb65c8c70e85e6cf01d2006dc830100049e2a49329ce22fe6]))
              (.leaf 5237 (packHex 0 [
                0x255d7b,
                0xa93abda420227fc01f4007b7c30200022f4771d3dec186e2]))))
          (.node
            (.node
              (.leaf 5238 (packHex 0 [
                0x40000000000000002575b0abfb9dc88fd7bbe04340117,
                0x506020021db9611013176cd1c1020004fe0dfd01deeb5556]))
              (.leaf 5239 (packHex 0 [
                0x600000000008958406,
                0x31aefe75786655fe01720c322443ac9080a0000000000000,
                0x53ed05372416de097047a5214c14280957d8e104dfd0673f,
                0xfba45fd26d8040800a518a0c00196a4cfd36d4ef22e80005,
                0xb03060043df6c2c2954a560f810600029f70c40e9c45fc3e])))
            (.node
              (.leaf 5240 (packHex 0 [
                0x400,
                0x219a795e7ce47e50bf16dc2079402e8506020,
                0xbe1d92369b83c6e540000961820003dd8cfd5e0d2c406e]))
              (.leaf 5241 (packHex 0 [
                0x3000000000024b197fecd72f39b33305a,
                0xb84322034dc49e30c804834933206b5a56eecf2402180057,
                0x885020006df38d7c45d229b1010300030f25b85953540e7e])))))
        (.node
          (.node
            (.node
              (.leaf 5242 0x100026e0d688979a39a36)
              (.leaf 5243 (packHex 0 [
                0x200000,
                0x6470031d1c39c4b086fe9c431621cf41b1a908020,
                0x13daaea2f620e388080001cc1820002ab41449a64a5c996])))
            (.node
              (.leaf 5244 (packHex 0 [
                0x40,
                0x36ddcd8ff7098bb6240004fa2030002b0520679a8142ad2]))
              (.leaf 5245 (packHex 0 [
                0x400000,
                0x1542fc4a8736e3ac11234d4a2b1ec2dec3a74e88040,
                0x3b536393bd29cd4e300002a41840004331b844375a9572e]))))
          (.node
            (.node
              (.leaf 5246 (packHex 0 [
                0x200000,
                0x141e95697143b04bd74e79acb124161811448c7020,
                0xc3c271f6af8c171f740001701820002c6a7bf2fa6b5e49a]))
              (.leaf 5247 (packHex 0 [
                0x4addf1319969039a1da6c0294007b,
                0x38502000a681672be9699d9a41020002066e4525bd7624d2])))
            (.node
              (.leaf 5248 (packHex 0 [
                0x400000,
                0xaecf38ed1b5a601d908c7a50319422d424d9f48040,
                0x6a22eb7be4ed55884800021a1840005b5093f883dddff46]))
              (.leaf 5249 (packHex 0 [
                0x600000000002134ffc,
                0x3e27bc45189ae30e4191f62f583d7ae080a0000000000000,
                0x47b0728d45a40d53c981d7e1401338089fd8e10643dfde6a,
                0xbca81abb2a803e0009ad8a0c00efcc9eb8e423bd94b80005,
                0x6c306016aebec4c86c1e1f86810601b26709e215b6e7672e])))))))

/-- Kernel-checked Algorithm 1 certificate for `5186 ≤ b ≤ 5249`. -/
theorem certChunk_081_ok : ∃ node : CertNode, verifyNode node 5186 5249 = true :=
  ⟨certChunk_081, by decide⟩

end Papers.arxiv_2406_06191
