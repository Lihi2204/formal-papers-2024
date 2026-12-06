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
# Algorithm 1 Kernel-Checked Certificate Part 18 (`3714 ≤ b ≤ 3969`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`3714 ≤ b ≤ 3969`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_058 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3714 (packHex 0 [
                0x8000000000057deb8e0de880,
                0x4cd110a6dbf38e414aa1884024010077a3f949da556431e2]))
              (.leaf 3715 (packHex 0 [
                0x80000000000000d47cc299dd,
                0x140b09be6a3786606c203cf0a3810002313a938b59307dd6])))
            (.node
              (.leaf 3716 0x10002ad42ef7d3f3b617c)
              (.leaf 3717 (packHex 0 [
                0x2400000000000000fcbca68529e,
                0xeaf16e130cc0b38038460c1c0373266b4dbfe929bf200007,
                0x6040e00a3b72c70b24358b5c408b0003a43f8c4dfd4b94a8]))))
          (.node
            (.node
              (.leaf 3718 (packHex 0 [
                0x1000000000000000193ae3,
                0xe62af0276e11c7023c009a0e3010002733fba00d0830db6]))
              (.leaf 3719 (packHex 0 [
                0x140000,
                0x2aa7cc2c281a29a33dc90fa4c508662057ef42020,
                0x2b1b2956b145c3df954998112004811181,
                0x8010f63668eb7167e7180001d8880c0057a907608be2513b,
                0x882060003efbeb069f839cc98085005d6fd28545e95a9faa])))
            (.node
              (.leaf 3720 (packHex 0 [
                0x140000000000,
                0x5d6a44055d79233801f96c02ea42466308b9cd9224000000,
                0xd9488202b3c26fd0e03238d44284e30384ce204000,
                0x1fa7813dcf16c6a26bc6f784303bc016b4238,
                0x7afeee3288d548d86acf2016e00493e30601901464802333,
                0xdd38f0008c000ec42850068af7421e1ae680b7e00017d102,
                0x8003113255bc92dad55900002606140032759bbb91138481,
                0x5020c006966af2868b8da527808a0002bb5a72e54cda4626]))
              (.leaf 3721 0))))
        (.node
          (.node
            (.node
              (.leaf 3722 (packHex 0 [
                0xa00000000001c653e5,
                0x6c7e1e09fdf43f4df6b212331845d4d49100000000000000,
                0x17dff290efb9033b68eb29210c0ef005ad68e18070d5cdf6,
                0x61e6bbe6dd80230003b10a14008522332943a5dd3c680001,
                0x3030a000c97daa48b0a18645c08a000365f14ec0e9510fde]))
              (.leaf 3723 (packHex 0 [
                0xa0000000000016f793c300976ac62d,
                0x2ee061628433182bffb101000000000000000799584c3a7d,
                0xf71ed2eb20c08900240d8c0c00ca8d76fcb735359ae8000e,
                0xc440600160d0e71a397296518105000bd28191787d3c505e])))
            (.node
              (.leaf 3724 (packHex 0 [
                0x200000,
                0x9f589b33ef51bda2b2afc30531b2268c2ba6588020,
                0xa0e76c2affdc46cd000025a1820007144f616a68283d7a]))
              (.leaf 3725 (packHex 0 [
                0xc0,
                0x37c566477501bb7f280003b020b0003405ee321918a1b58]))))
          (.node
            (.node
              (.leaf 3726 (packHex 0 [
                0x114882,
                0x10dee6dd7608a8a011c0030482810003735a007c154d3356]))
              (.leaf 3727 0x9159b7b816390a832))
            (.node
              (.leaf 3728 (packHex 0 [
                0x200000,
                0x259b6909451cdffdafc5605310012880ce3a88020,
                0x10f987b7e71ec866d80001461820002e3f55b0e54eda83a]))
              (.leaf 3729 (packHex 0 [
                0x11e9e5,
                0x280d317d986da720146003ccc3010002a11de1daf85d18ee]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3730 0x10005eb40aa40b2ef6dae)
              (.leaf 3731 (packHex 0 [
                0x6000000000000019c756ae660ed7a,
                0x116d140612010a006c5b0e080028c7e5b6357f3de978000b,
                0x6c404000d7c3d9a207582b7f8083000566e280be261681c4])))
            (.node
              (.leaf 3732 (packHex 0 [
                0x800000000002bd68afe2ffdbc389a7,
                0x6e8c4d23f05f307c172920c000000000000003b661d56a12,
                0xd4aa5269e6c08c0025528c0800cfb5dcca6e0e54ea480005,
                0x9c404000e9aa096119bd80a200840002e73055357f73dd1a]))
              (.leaf 3733 0x10003c8ff4234714770ae)))
          (.node
            (.node
              (.leaf 3734 0x5d925c005f063b2ea)
              (.leaf 3735 (packHex 0 [
                0x40000000000000003d5b619be5dc12a81634603a400db,
                0x88602004c3dfe35ee51849040102000a1f7fc56a44d966be])))
            (.node
              (.leaf 3736 (packHex 0 [
                0x3000000000005c58a89b83287dc68c37f,
                0x381d1c0284c2f04e880419572115ba08a26a4a0401c40041,
                0xfc502000a92cef1afb988a494103002ee2e6a9b14b3a8492]))
              (.leaf 3737 (packHex 0 [
                0xc0000000000000033292676193,
                0x403e68ca29c0ad0034fa8c08071bdc7bbb33daf5b1900007,
                0x144040004f89cc71040e64d540830003250b7b18faf8297a])))))
        (.node
          (.node
            (.node
              (.leaf 3738 (packHex 0 [
                0x3000000000000695ee4cece01acd0200f,
                0x5d1122160c113618804026cc09a08b4d7611ba4012c0021,
                0xc45020002cea1313196c7931c1030019e084ce5415887314]))
              (.leaf 3739 (packHex 0 [
                0x80000000000000aae01fe71a,
                0xd1fa7a542b6f85b05bc02e63a38100047d3df5e962e33982])))
            (.node
              (.leaf 3740 (packHex 0 [
                0x6000000000021db14d49046b7e8bcbf1c,
                0xd7f1ec2e083aa9dc908f92992aeb488640bd3e801ec004c,
                0x7850603640f93ce30b58d29d410600035c634bc3ca774d10]))
              (.leaf 3741 (packHex 0 [
                0x30000000000001e0e3c3f1b35d31e9a91,
                0x46a10fa11d80c170880400d78ff706ed4325e58c0104001a,
                0xac502001c6920ca4646e7e0281030002cfa79e3190ab6b16]))))
          (.node
            (.node
              (.leaf 3742 0x3332c8593aaf10fa2)
              (.leaf 3743 (packHex 0 [
                0x30000000000003fcad2ef78b8dc2f836d,
                0x9cc711414840f41e08040175fe650a4bb4350f080120001f,
                0x285020009558dc0338267f2bc1030008b2254826870cf29a])))
            (.node
              (.leaf 3744 (packHex 0 [
                0x140000,
                0x144ba14ce78e59f5859e6fe9ec6688ec0998cb2020,
                0x15a08ca803e3440a9236b6816700708b181,
                0x881786cf5a7b1902a89b000293880c001f4a7fe0ea1ca4c2,
                0xd8206000db2360f3e5dfa8d8c08500040d7a01ff346870ca]))
              (.leaf 3745 (packHex 0 [
                0x8000000000007f3365e47b68,
                0x32bc1ee729988dc13a8168f3c40100069e706195f10fb056])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3746 (packHex 0 [
                0x20,
                0x1002fc312abea3913c0004c2201002197d89819ca65e586]))
              (.leaf 3747 (packHex 0 [
                0x300000000000433cb0558215299afb8fa,
                0xb2791ae260c2abaa88041f68cbe063cdaffb6b8401b4003d,
                0xe4502000993401d40d082fcd410300057c66545660bf3a3a])))
            (.node
              (.leaf 3748 0x10007d72deedde874f260)
              (.leaf 3749 0x10002546b07d97f272ed8)))
          (.node
            (.node
              (.leaf 3750 (packHex 0 [
                0x200000,
                0x15dc63b802fd63f063ca3e56f18420f02195cc8020,
                0x4fde60a064c137188400021018200035c73c4d6b788a234]))
              (.leaf 3751 (packHex 0 [
                0x80000000000001c63c6f9f78,
                0xa7cc00cd49f1855053602783438100039a040bd8cd2ac3c2])))
            (.node
              (.leaf 3752 (packHex 0 [
                0x80000000000001,
                0xad4b2442630097455cb0e7e1b01d201141c0e0c419ce4770,
                0x2df732eef1803980087f0a0800cfd729b19a3f0dfaf80002,
                0x14304001a60f31559f63e1e44084004d5b97fedaecd64192]))
              (.leaf 3753 (packHex 0 [
                0x200000,
                0x203710063907380c7c708f07c06b80261b47020,
                0x215ac55cab5ff81a400008c1820004160f2a5a784db01a])))))
        (.node
          (.node
            (.node
              (.leaf 3754 0xa172ff09a09f7fe4a)
              (.leaf 3755 (packHex 0 [
                0x200000,
                0x1b3ad6725e8fed7b440755030f811c40c021c8020,
                0xaa4426ed5ddff9c8400013a18200022780c0bcd1804b3a])))
            (.node
              (.leaf 3756 (packHex 0 [
                0xc00000000000000676c10d06bf,
                0x136c3b0bed40bc003cc78c080132781242eedc0429080007,
                0xc4404000b306d8601c6c572740830006cd5c917e2c65e506]))
              (.leaf 3757 (packHex 0 [
                0x300a1a,
                0x6cd1a395c63427a0086000e0628500103a13aeb8d8e282a0]))))
          (.node
            (.node
              (.leaf 3758 (packHex 0 [
                0x1000000000000000a46c46,
                0x7b200e15a5b119b02d600e5a230100034e84453733db9a76]))
              (.leaf 3759 (packHex 0 [
                0x4f4aa7535d7c97d972908033000b0,
                0x7c602001b1783bf65d652f534102003cda1855df697711de])))
            (.node
              (.leaf 3760 (packHex 0 [
                0x140000,
                0xfc25ce1aca57982b2845ffeac58874106cc6b2020,
                0x5eead6f98f14a98dce0aa8130005568181,
                0x8032dc6283f7aeff1113000218080c008338d1643f895387,
                0x206000ba33cee3096060f4c08500026ff2466755571502]))
              (.leaf 3761 0x256b442dbb781fac2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3762 (packHex 0 [
                0x80000000000066,
                0xb62962f3dd5814ee03fc43627c32302ab71100d486950434,
                0xf88b12040f80568010c48c0800324a32bf8ef81509380003,
                0x48304000b997dea695353b8d008400029e36e7f5b438b0f0]))
              (.leaf 3763 (packHex 0 [
                0x8000000000014a8f1150fcd9,
                0xc3af755b452b8d612e215195040100051682463dfeb9153c])))
            (.node
              (.leaf 3764 (packHex 0 [
                0x10000000000001059dbff4964,
                0xb80fdf67b1f087307f204fbe2382000246f79030385c03a4]))
              (.leaf 3765 (packHex 0 [
                0x30b481,
                0x2bd0ca1dd847d2200d6001e14284001390c22746aa838e8e]))))
          (.node
            (.node
              (.leaf 3766 0x252c46dc326074c46)
              (.leaf 3767 0xaccbbc8cd1a37505e))
            (.node
              (.leaf 3768 (packHex 0 [
                0xc0000000000000098f144b898b,
                0xbccf90216ac0ac00348c0c08002407a3f174971660b80007,
                0xc404001944e2b79d504a9bd40830004d4203c54555b1ad4]))
              (.leaf 3769 0x129395bc9ccba5db92))))
        (.node
          (.node
            (.node
              (.leaf 3770 (packHex 0 [
                0xc00000000000000e5dc9f2657d599,
                0x3b63425e1100f3005d520e100059b0c6ceaac394a150000a,
                0x54408000cde3dc192660bab9c087000369bcdbb5d27e96c2]))
              (.leaf 3771 (packHex 0 [
                0x200000,
                0x23962b760e73d84e410760b0ac0aa80521b47020,
                0x25faaa8708ad3e30680000ce1820002918d2f49d36b0b9e])))
            (.node
              (.leaf 3772 (packHex 0 [
                0xc00000000000116,
                0x4cdf79c36db954467e95be2402b78219c590140000000000,
                0x1a41d28df0c305882fb6dc0a1802f408c1005ee56cd2,
                0x1e02283c0000258004268a0c0099a15e8582d891fd480002,
                0xe83060065a07846d16b09d504106000cb5aa09ef610f549e]))
              (.leaf 3773 (packHex 0 [
                0x180000000000266077a5255bb,
                0xcbcc2584adff8c2108e10f0124030005f9719337618e9216]))))
          (.node
            (.node
              (.leaf 3774 (packHex 0 [
                0x20,
                0x29ef2a0eb5a492fd6000064e20100026ec53967d32fb7ce]))
              (.leaf 3775 (packHex 0 [
                0x800000000000045ed5c7e9f6,
                0xcd37c6bd43f48930b3408d6fa401000368c6e1c44885a962])))
            (.node
              (.leaf 3776 (packHex 0 [
                0x40,
                0xba8a6f241fd3c35a74000ab2203000317e09dc5bb688936]))
              (.leaf 3777 0x95986804486c2317aa))))))

/-- Kernel-checked Algorithm 1 certificate for `3714 ≤ b ≤ 3777`. -/
theorem certChunk_058_ok : ∃ node : CertNode, verifyNode node 3714 3777 = true :=
  ⟨certChunk_058, by decide⟩

private def certChunk_059 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3778 (packHex 0 [
                0x200000,
                0xa6aba9e575fd67f48ab7b709a090403e2007020,
                0x71dde190c6bfab6040000b218200052f8be7fb25444c66]))
              (.leaf 3779 0x2b9a99e5edf8d0d3a))
            (.node
              (.leaf 3780 (packHex 0 [
                0x6000000000000011633c15a095608,
                0x500079d614013100885d0e080498d7a8afa13a214ee8000d,
                0x4c404000383eee6ef275282c4083006335b3abcb102a9d48]))
              (.leaf 3781 (packHex 0 [
                0x8000000000000029454be18d,
                0x871c9e14189e84403de01802e381000bddfe918ed9974ff8]))))
          (.node
            (.node
              (.leaf 3782 (packHex 0 [
                0x20000000000005f0a5b8e42,
                0xf0ad18445b191744a85bb0497932038000000000000041c9,
                0xb9d8aca54a7ac90bc784403d001773c38657e808ba7b806b,
                0x38638a0144003be22850061939980d58b2a47b00004c7102,
                0x80096ccc895f026f90740000618614004d6e12bc07a28dbd,
                0xe820a00135d150398742beac40880002f736536bf9661f42]))
              (.leaf 3783 (packHex 0 [
                0x80000000000000,
                0x42b9d91a6b974f354762ec61401308087de0e0c5e4363352,
                0xad931b54ed00298004fd8a0801735f4b34bf3a82a8880001,
                0x74304000780fd2fcf7b70d4dc0840007cb30ea11ab01927c])))
            (.node
              (.leaf 3784 (packHex 0 [
                0x119cf1,
                0xe593417e6eee8f6010e002c6a2810010924c4a562fb64920]))
              (.leaf 3785 (packHex 0 [
                0x10000000000004ce121965197,
                0x4eeb4f3664ff8880a06075768402003215ecbd9428065c9e])))))
        (.node
          (.node
            (.node
              (.leaf 3786 (packHex 0 [
                0x14d2b3,
                0xa8618c28d0b2a66015c0043e0301000438e95c22b757779a]))
              (.leaf 3787 0x3b3fd41004c2b55b2))
            (.node
              (.leaf 3788 (packHex 0 [
                0x10000000000090bec003ff6d6,
                0xdb30e23ddcd2909198022cc904820003b710744dabfafc1e]))
              (.leaf 3789 0x10005d60bd48e24efc33e)))
          (.node
            (.node
              (.leaf 3790 (packHex 0 [
                0x80000000000002d4aa62ac37,
                0xb412e02a040f881095e068fee4010003832c85a3402c0ebc]))
              (.leaf 3791 (packHex 0 [
                0x6000000000000008935a290e7d06d,
                0xab2422ee10c0f1005be10e0800da3c7ac33dab878078000a,
                0x38404000848067a2466e5bdcc08300048b222c7316a516d8])))
            (.node
              (.leaf 3792 (packHex 0 [
                0x600000000000000b45f58fa1df7e4,
                0xa4dd3a5e1241108070d78e08001e5c36b7d2ac8f4b08000b,
                0xb840401f29f74c2e3de4911e408300033354b622e914e46e]))
              (.leaf 3793 0x36168896bdcebf404)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3794 (packHex 0 [
                0x80000000000000,
                0x7b3fd46a9f0f26f992ef57617818180c94d8e0c7cba8670c,
                0x470782e0d280320006b38a08000318c9313744d18bd80001,
                0xc8304001340edd18f5031f3bc0840003c8ec473357552f0a]))
              (.leaf 3795 (packHex 0 [
                0x80000000000003,
                0x9bcfa8c39081bc03575f4221b01d40115b00e0c276896379,
                0xc6eae0057280398008878a080062579c4e83578a57600002,
                0x183040083a7c9254fb487c8cc0840002112e67900286cd56])))
            (.node
              (.leaf 3796 0x100031356ba74ba58f306)
              (.leaf 3797 (packHex 0 [
                0x400000,
                0x24747f09a0ac0163eddf21f51301770130e548040,
                0xf6f42210f2fd5a1b400018c184000482579570a084542a]))))
          (.node
            (.node
              (.leaf 3798 (packHex 0 [
                0x5073086353ed7dbe23b3002780073,
                0x20502005754d233d3323d74681020002a3578eccba66d3f2]))
              (.leaf 3799 0xce966ba042925f7c2))
            (.node
              (.leaf 3800 (packHex 0 [
                0x60000000000000095a6257205c7ee,
                0xba8e9c61180fd80641f0e08006c41d54cc3d0bb7ae0000a,
                0xd040400038d2b690196b2ed54083001ba5b487a06a67fd66]))
              (.leaf 3801 (packHex 0 [
                0x1000000000000000240397,
                0xd5a6d9c042b168501fc007e7a3010002e4fa45054be24b7e])))))
        (.node
          (.node
            (.node
              (.leaf 3802 0x1000512741a5cc03e0fce)
              (.leaf 3803 (packHex 0 [
                0x80000000000019,
                0xf723108a7ad37f7b667c47a28032982b423900f069eb15bd,
                0x26254281b00570010eb8c08000f61146661af9051f80003,
                0x4c304000b67e9ba612dcd8ca808400029a3d04c4d269ccb2])))
            (.node
              (.leaf 3804 (packHex 0 [
                0x1000000000000009284dadddf,
                0x26c9b59e55ed85204f20243363820002f07761d8664a7264]))
              (.leaf 3805 (packHex 0 [
                0x60,
                0x223e507dbee5d1a4040006c42050003aa2713dd4d8b4712]))))
          (.node
            (.node
              (.leaf 3806 (packHex 0 [
                0x101058,
                0x8eed2e7faeac43e007e000c6028100028aab3a7e13ba7530]))
              (.leaf 3807 (packHex 0 [
                0x20,
                0x3b9c302cfe14e364b400091a20100025a3789ac472ab448])))
            (.node
              (.leaf 3808 (packHex 0 [
                0x80000000000002,
                0x6e410209612b8f670c8e91215815600a4b40e0c2875dc9a2,
                0xecc755e845802d8005c38a08001c7eb3820878e092880001,
                0x9c3040017d82708acc2e74c4008400028f1d60151a807302]))
              (.leaf 3809 0x1000391ff904cba6b260e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3810 (packHex 0 [
                0x200000,
                0x8c78e672acaac15379311910de0f380948747020,
                0x22ba8002164d5e2ab4000114182000284d674f53f67e69e]))
              (.leaf 3811 (packHex 0 [
                0xc00000000000630,
                0x400b9fe58cb9ddf4a800222bc392034f8110140000000000,
                0xc5b2c15a656d504b5e55840ca8045030c1025a204626,
                0xc32c28d4da802d00059e8a0c0272a67d0bf18875cd480003,
                0xa8306005e58557bba029fe3ac1060003b3d5362f49a33b58])))
            (.node
              (.leaf 3812 (packHex 0 [
                0x10000000000008af4312c7551,
                0xaa02635067928a80d7a0c0520402001d3d53dc0d325008ba]))
              (.leaf 3813 (packHex 0 [
                0x1c0000000000004c1454a527a375caceb8213c44850e0,
                0x3b942203000000000000001bfb602338b2702171303f8176,
                0x789618286eab0c4513575498c51006c000f411420008eb,
                0x9cbd11b2d1add80000f68810004b0620bb4940b823000000,
                0xf8308001eea73fe9043bebb3008700040d4b4bf2e865782e]))))
          (.node
            (.node
              (.leaf 3814 (packHex 0 [
                0x3000000000013aa602c8571e6949abe7d,
                0x6783200309040226c9043cea0c95e4a47b68419c02000051,
                0x1050200091811a799882c8af010300040fd73cf5d878ec84]))
              (.leaf 3815 (packHex 0 [
                0x8000000000015ae91e81af44105e5f,
                0xc587dde38c526861895900c0000000000000005c350491d3,
                0xf468f2dfa3c07d801f208c080074c3a93220e5c5e8d80004,
                0xf4404002542763507774c56e40840002498cba9f7b128adc])))
            (.node
              (.leaf 3816 (packHex 0 [
                0x400000000000000067229c55d4448069f1e8e0488013c,
                0xbc602003851ae4ade5da5109810200027e192d53c795d4a6]))
              (.leaf 3817 0x22d9ed30b8c6b1d9a))))
        (.node
          (.node
            (.node
              (.leaf 3818 (packHex 0 [
                0x4000000000000000a697282cac5ab7625158604a00147,
                0xd4602000afe7db610bd277220102000239c5d5f91845601c]))
              (.leaf 3819 (packHex 0 [
                0x8000000000001fad6a1e736f6f534c,
                0x8753e222682fb0273c1900c0000000000000004033bafbac,
                0x707ccaf25cc053800fb88c08005b10c1e127929d2bf00003,
                0x24304000682dbc5a106f6a0ac0840003f5c3fe1761de1856])))
            (.node
              (.leaf 3820 (packHex 0 [
                0x200000,
                0xcc11fbd7d599a76a1e555ed136182c140ffc8020,
                0x2c22df1c8ffc7d304c0001961820003ab427bf96229d6ea]))
              (.leaf 3821 (packHex 0 [
                0x100000000000206b897837296,
                0xe63eb27a4cc88b80f540ee5fe4020004eab854141baeaede]))))
          (.node
            (.node
              (.leaf 3822 (packHex 0 [
                0x60000000000000d300ae5fe197b0d,
                0x1a29fd1e1bc1e40126120e08014cabca25beb41c41b80016,
                0x304020008cf089254594261a8103000254bdc3572c5ae8c0]))
              (.leaf 3823 0xb01bc4ce81c89bd20))
            (.node
              (.leaf 3824 (packHex 0 [
                0x1182e1,
                0xc746de303626132012c0034e428100022f80dd31304f00b2]))
              (.leaf 3825 (packHex 0 [
                0x20,
                0x33d0895a331e267dc00044c2010009b61de4946dca28d2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3826 0xa90a900df008fb0ea)
              (.leaf 3827 (packHex 0 [
                0x5ada19345529219580c2802d80091,
                0x1860200134683627f878bd0e8102000246aec0989377c5a6])))
            (.node
              (.leaf 3828 (packHex 0 [
                0x80000000000000,
                0xef1f02268dbd8268f12a01a18c19e80e3138e0c3457f79eb,
                0xd2057dffbe80348007550a080062c9ac6003f613a9380001,
                0xe43040010f1b703c19d997d5c08400032c7a41340c7fbcb8]))
              (.leaf 3829 0x103c10eace758ec7b5fa6)))
          (.node
            (.node
              (.leaf 3830 (packHex 0 [
                0x200000,
                0x20038db5ca59b375428f1070b80ba005ee407020,
                0xf416b184c69623e840000dc18207bd2b83b02fc6d65df2]))
              (.leaf 3831 0x44792d150fba2c9ca))
            (.node
              (.leaf 3832 (packHex 0 [
                0x8000000000000005fcd0e88f,
                0x23d49826329983f0374013e6638100032c427abc466fdb9e]))
              (.leaf 3833 0x22ddf3c9eb520727a))))
        (.node
          (.node
            (.node
              (.leaf 3834 (packHex 0 [
                0x10000000000000002043c5,
                0xf3e5781b4cc6e8f026a00af423010005f3f04691d4946ff4]))
              (.leaf 3835 (packHex 0 [
                0x4000000000000000e013011beba727de1540e04140108,
                0xf460200323285cea9e9f247a01020007ad97657b461d53fe])))
            (.node
              (.leaf 3836 (packHex 0 [
                0x6000000000000b1462330bcaf82992dd6,
                0xe4fd1681dcc1c6f1c808091787960fce064e76140170002f,
                0x1c5060020155f101ea228b454106000451569dc86135ccfa]))
              (.leaf 3837 0x200024a50d7035bd85ce2)))
          (.node
            (.node
              (.leaf 3838 (packHex 0 [
                0x80000000000312ead42a5d18,
                0x9d142658176690b19c4236650481000fa151450df9fb6442]))
              (.leaf 3839 (packHex 0 [
                0x20,
                0x2a7cdbd88a4e4cb3c000480201000926809433d08fd542])))
            (.node
              (.leaf 3840 (packHex 0 [
                0x140000000000002,
                0x4d50f7d3312d83b404f0b8e1901a480e8948e214761a710e,
                0x3fdb713eb20050800ed98a1c012b04418b4f2b4af4600007,
                0x9440c000ea1a206d58d21990c10b0002cb7607353f3ae036]))
              (.leaf 3841 0x5f47357f8d85eedfa))))))

/-- Kernel-checked Algorithm 1 certificate for `3778 ≤ b ≤ 3841`. -/
theorem certChunk_059_ok : ∃ node : CertNode, verifyNode node 3778 3841 = true :=
  ⟨certChunk_059, by decide⟩

private def certChunk_060 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3842 (packHex 0 [
                0x140000,
                0x412ce01681c0469474f3d69bc52869305c54e2020,
                0x1bd88afd959f3ee0c79268119004adb181,
                0x800c6d97a2b6d99f7ec30001e5880c00347da138ea49eab1,
                0x80206000f0e8193bf909124180850002674a3f0a9d63deb0]))
              (.leaf 3843 (packHex 0 [
                0x140000000000,
                0x4afb97924f2e06547dd9e8740243c69389297c9224000000,
                0x391ad6cec790323cde780547c44050403acbb204000,
                0x2c734bcc14e09777f3806d84403d201794e38,
                0x7bc0e277e16886883e9fa0174004baa30601e12133604eb0,
                0x398200008e000f2c285001cdf439a99884de1b6000185102,
                0x80023b6560c310cc1c67000027061800d86e2df4d71af0da,
                0x4020a00032728a30d8a76d94008a000380ef6a8d12b8047e])))
            (.node
              (.leaf 3844 0)
              (.leaf 3845 (packHex 0 [
                0xa00000000010b0dca1,
                0x2434c9e4065279aceb321e34a04952689100000000000000,
                0x13fda7441437645be6428761100f4805e5a0e180157e0ec7,
                0xafaf87723200238003cb0a140037bf4d503df72456280001,
                0x3830a000312f648a86ed691ac08a00061bf0cc5b52004b36]))))
          (.node
            (.node
              (.leaf 3846 (packHex 0 [
                0xa00000000000313e21e1f839f42490,
                0x21acf6e29434a02e32a9010000000000000001e36b3940d2,
                0xa66b3622a6c08c8025728c0c0096fa3077c6376135c8000f,
                0x2c406000c58e24962a11608b41050002793d33e9efc4988e]))
              (.leaf 3847 0x372aa5ae247a11698))
            (.node
              (.leaf 3848 (packHex 0 [
                0x140000000000000,
                0xc1d47faa1c10f163e3b637e1901a500e8e70e209793ded5f,
                0x8cc942e1238050800edd8a180004800f94f8a06462980007,
                0x9440c008566a0734dea64d19c10b00030ec1fa77c8b8f602]))
              (.leaf 3849 0x782469c03ede802ce))))
        (.node
          (.node
            (.node
              (.leaf 3850 (packHex 0 [
                0x200000,
                0xdcfddd1ff5cac7600e544870f411480b77187020,
                0x1d58b36270275dce28000134182000ffa26a825259a5286]))
              (.leaf 3851 0x2053eea799105eb28))
            (.node
              (.leaf 3852 (packHex 0 [
                0x60000000000008d9b192c25657d68458d,
                0x203b16a1ddc1c88688080abd5ee970eb8bae489c0170002f,
                0x385060008b1ac922b4fadd734106005266f01dbe740e831a]))
              (.leaf 3853 (packHex 0 [
                0x1000000000000a501535fb529,
                0x55019ec1e2c48ba0f940f4e00402000c74f327bcd5bce946]))))
          (.node
            (.node
              (.leaf 3854 (packHex 0 [
                0x1f4483,
                0x6173474375d7132022e009470301000a7a6be3902e2bfc7e]))
              (.leaf 3855 (packHex 0 [
                0x300000000000047da4c83597c08f7434d,
                0x5cbf1541b6818b904804055ed822d2acf8dc37ac015c002a,
                0xe8502000b9f0717e536d77be41030002be75ced4aa32a1fa])))
            (.node
              (.leaf 3856 (packHex 0 [
                0x10000000000000011990cb,
                0xcfc8d6878aa3455031e010c84301000521feb6592ab2fec0]))
              (.leaf 3857 (packHex 0 [
                0x200000,
                0x1a0adac4b431fddde959bd810e60ff40a08807020,
                0x5d64bcf2de9a78e3c000120182000234b8379de8e700a6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3858 (packHex 0 [
                0x10000000000000051d3a16,
                0xb3e68609ab262a702fe00fa8e3010005f0e04e2a5213e62e]))
              (.leaf 3859 (packHex 0 [
                0x200000,
                0x140adaba6b62b0079ed74b38f13a1894149da48020,
                0x13b2817a378cf6e5c400019c1820002b5afd5dd11e2d0ba])))
            (.node
              (.leaf 3860 (packHex 0 [
                0x400000,
                0xc06912665600250958db6230c80d040725447040,
                0x1ce62c0275cec4d6ec0000f21840002d5a73bdaf8bbbb62]))
              (.leaf 3861 (packHex 0 [
                0x300000000000043096b7d1d3830c5d4ee,
                0x583b14c1a94177c6880401a8d4e360b543555e1c01540029,
                0x745020003b38462a6479debf010300074ff385b2ce0328a8]))))
          (.node
            (.node
              (.leaf 3862 0x9643ccf3328a3e1f2)
              (.leaf 3863 (packHex 0 [
                0x10000000000000007c0ffb,
                0xbf900421220e28902cc00e0c2301001ed9e2f8c6c0f7810e])))
            (.node
              (.leaf 3864 (packHex 0 [
                0x800000000000d93f4b93a81853d1d4,
                0x28deb6e3604c80562a1100c00000000000000090a52fd069,
                0xb0e49514314077001c598c0800749d90df720bb8ec880004,
                0xa83040015de3138591c3190b80840002d8e4834fc6836a0a]))
              (.leaf 3865 0x5a2dd8c3b0ef65bd0))))
        (.node
          (.node
            (.node
              (.leaf 3866 0x10006d4e052f84c443728)
              (.leaf 3867 (packHex 0 [
                0x3000000000003a9d3d39eab2e72cf89b0,
                0x627b1b0266c2b6df88040fab58cc7655638e811c01b4003e,
                0x74502001618acc0d4a055ce7810300028ca7b5b974d3d04a])))
            (.node
              (.leaf 3868 0x10003f223b2b01bd0f834)
              (.leaf 3869 (packHex 0 [
                0x60000000000000005a841f,
                0xf1daf7e531e8bcf01ac005f5a3080003550e8a77a4b4b874]))))
          (.node
            (.node
              (.leaf 3870 (packHex 0 [
                0x3000000000002d8ea5894cc57bba201d0,
                0xca7b1b426c82c16ec8041314548f8af45036090c01b8003f,
                0x1850200048d3f862ce1425ecc1030002367b9d905acd338c]))
              (.leaf 3871 (packHex 0 [
                0x300000000000178a4d58e82397d72abcb,
                0x6bd517a1fb81f8abc804080ac5a9b975cfb3f4b401800032,
                0x785020013804e9e05e4e05cac103000d3d00b1e48eba78f2])))
            (.node
              (.leaf 3872 (packHex 0 [
                0x80000000000003,
                0xe2edd9472c4b643290725761d020501482f8e0c57fedd71a,
                0x8555ae6af8803e0009a90a08009d5bbcd1e92a1ab6300002,
                0x443040138af5e282ec45eb4140840005134b734fa7690c9a]))
              (.leaf 3873 (packHex 0 [
                0x200000,
                0x6e7af2d15b2174e407d18721918821882299648020,
                0x5521188d28d707b4c0002161820004a3c689b8b22e5c2c])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3874 0x1000291c25c44cc6d9552)
              (.leaf 3875 (packHex 0 [
                0x1c000000000001230a59cfa143bd3c6823d8644,
                0x5051a03c8c22030000000000000004c6e4248bed6008dc11,
                0xa58179007a381828ab2decf8b88678a4301006c000f6b142,
                0x756384148c58a952640000f888100049a0f54590a4ab2f,
                0xe02080014d5b234f2709938fc0870007518bf43f9a873396])))
            (.node
              (.leaf 3876 (packHex 0 [
                0x59dbc6fd03c8387270ad4033400b2,
                0x2c6020000208ea4018aeaebdc1020002f474cab3f67a92d8]))
              (.leaf 3877 (packHex 0 [
                0x400000,
                0x208087c88b35cb316f5bfd50c80d0c072e5c7040,
                0x2bb446d80e53e90d680000f21840005c95a00025fe9205c]))))
          (.node
            (.node
              (.leaf 3878 (packHex 0 [
                0x5530804aa030b9ee78adc031800a8,
                0x10602002cf4af058ebb01be1410200045d944f115cf79e00]))
              (.leaf 3879 (packHex 0 [
                0x800000000000003939a8c7a2,
                0xbe4afda21dba849043801bcae381000cbc772bd5bf66700e])))
            (.node
              (.leaf 3880 (packHex 0 [
                0x40,
                0x65cc67da4c4acc61f40007702030002b19af33868816058]))
              (.leaf 3881 0x3690502f23fb1ad44))))
        (.node
          (.node
            (.node
              (.leaf 3882 (packHex 0 [
                0x101a14,
                0x1bf38e41af1f78e0098001106281000275141cbd3656c58a]))
              (.leaf 3883 (packHex 0 [
                0xa0000000000006986a4eb9aff07569,
                0xb97c1562402b70219361010000000000000000d0614e49cf,
                0x5c092c1199c078801d000c0c005a275c4f51a0158248000c,
                0x8440600048a75c88774e3d9dc1050005114303e7fc172512])))
            (.node
              (.leaf 3884 0x10003cfde3f7799337086)
              (.leaf 3885 (packHex 0 [
                0x90000000000078bdd5588ad547fa73685,
                0xaa871cc29fc3253d880c2ea9d24786d7e3ca1d3c01d00044,
                0xe450a004c48b0da109f07d1f4109000438893722e5dd37ea]))))
          (.node
            (.node
              (.leaf 3886 0x2578d3e6b62c5f766)
              (.leaf 3887 (packHex 0 [
                0x200000,
                0x17bd165820345237f5b653db31a6250028c8bc8020,
                0x1174b9fb5a8f4f0a7c0002441820003665286bd54f57100])))
            (.node
              (.leaf 3888 (packHex 0 [
                0x200000,
                0x6f7bceb74739b445994648f831e42cd8382fc48020,
                0xa480fdbca9f7195280002a82020002a75b437dc79e6f06]))
              (.leaf 3889 0x1002c2ac0ec463b88ef5e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3890 (packHex 0 [
                0x80000000000000025b9ad49b5ba6f6cbdae4605040176,
                0x98606005d190443a69c9eac24105000221ca94fd2d6b9e1c]))
              (.leaf 3891 (packHex 0 [
                0x200000,
                0x5229aef34a7a15d921e19f08a07bc0301d07020,
                0x17f5e94df3d0865b4c00009c18200077db4b8270c5aa386])))
            (.node
              (.leaf 3892 (packHex 0 [
                0x300000000000036946940a3a0d5339448,
                0x5fe510a13640de660804014b2bd7108344d97a540114001d,
                0x34502004e167ac7d0b6e08a7410300383624315ffa97dece]))
              (.leaf 3893 (packHex 0 [
                0x600000,
                0x3f86f5c16f8cddab7124ffae717e205c209eac8060,
                0x3dc372f5f9c8fa0440002061860004a20bb2ad1a5ccf42]))))
          (.node
            (.node
              (.leaf 3894 (packHex 0 [
                0x8000000000001a,
                0x1c0811028bf467d4c567e4e26c30582821c100dbc7b0525f,
                0xe2055412968054000ffa0c08003f502546ac582c09c00003,
                0x2c30400132226b0c01b0c2ea008400098690b5404953139e]))
              (.leaf 3895 (packHex 0 [
                0x20,
                0xcc84269ecb2571dfc0003e620100046590e8ab8f5cf5ec])))
            (.node
              (.leaf 3896 (packHex 0 [
                0x1ca88f,
                0x45017631023970e01b20061bc30100066aa4726565e222ae]))
              (.leaf 3897 (packHex 0 [
                0x80000000000736f29da011dd,
                0x839a01178de58dd13ce16d4e44010003304c36c6afe58f90])))))
        (.node
          (.node
            (.node
              (.leaf 3898 (packHex 0 [
                0x9c77a17192a6506888fa003e400f4,
                0xb06060172ad2a31146383dc3c1050006ee246d72a7d23e88]))
              (.leaf 3899 (packHex 0 [
                0x1000000000000000191734,
                0xde4e7cafd4945a501f4007b3630100037e0f5ccd52377736])))
            (.node
              (.leaf 3900 (packHex 0 [
                0x600000000000f3dbc3,
                0x1124ea2eda85afabcdd1c428d02fff8080a0000000000000,
                0x23c23610ecf253453ee45161281110071328e1047056a2d1,
                0x7b114fa5fb80390008578a0c00add01558e023fc73780004,
                0xe830600470d90e1b317196f7c106000a10169fac6ae8cc26]))
              (.leaf 3901 0x10002a16f76a1cc35c60e)))
          (.node
            (.node
              (.leaf 3902 (packHex 0 [
                0x20,
                0x2b3b03038f4b30c2240009282010003325e7907986182c2]))
              (.leaf 3903 (packHex 0 [
                0x191f9f,
                0xdcfc98b8bd6324201b80063c430100090308b6e8af7a57c2])))
            (.node
              (.leaf 3904 (packHex 0 [
                0x10000000000007488987e6b12,
                0xc5068db928338940b4408eb5c402000262db1aaf3c0b19ee]))
              (.leaf 3905 (packHex 0 [
                0x140000000000,
                0xaab02eb33a1dc644183ca6ab24748aad0cf0ca2020000000,
                0x12d8ad1f2e3e58d8f9984b819e008ec01818036a8,
                0xb8c8933ce0a13d000313080c008dd01476d5b8399b100001,
                0xc3040001a24919982c57b6b808502a0fe5574c9e76fbd26])))))))

/-- Kernel-checked Algorithm 1 certificate for `3842 ≤ b ≤ 3905`. -/
theorem certChunk_060_ok : ∃ node : CertNode, verifyNode node 3842 3905 = true :=
  ⟨certChunk_060, by decide⟩

private def certChunk_061 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3906 (packHex 0 [
                0x2000000000000517c3d6d38,
                0x689ba2bd5315a444c05dd04c4a920380000000000000a853,
                0x308306bc833f4879c184503e20183883864126527d3d0e19,
                0xd6a9e40148003d84285004013094c7bb04f2aee0004e1102,
                0x93d587c18b8b889c300006306140063611a804c27d00a,
                0x2820a0085ca551327c16f31ec0880002e56321ce6a499746]))
              (.leaf 3907 0x3e7b6a8d63c7d76c2))
            (.node
              (.leaf 3908 (packHex 0 [
                0x1000000000003cc56a9cb0aea,
                0xf8bf74aaaae18de13f41720944020010cbbdf41721a0952e]))
              (.leaf 3909 0x10003b39de30df71da650)))
          (.node
            (.node
              (.leaf 3910 (packHex 0 [
                0x10e251,
                0x5b54a033be51b94010c002bfa28100020fa07c2ef2060122]))
              (.leaf 3911 0x371bbd6003a065eca))
            (.node
              (.leaf 3912 (packHex 0 [
                0xc00000000000000513a9291717,
                0xf56d8454fcc0b7003a398c0800a78cfc17cf902167e80007,
                0x844040024102d2fe0b370c7d008300093896278a11f115e6]))
              (.leaf 3913 (packHex 0 [
                0x100000000000000107172d,
                0xa61093e7520217b028a00bf223010028cf5503605b28ec46])))))
        (.node
          (.node
            (.node
              (.leaf 3914 (packHex 0 [
                0x80000000000014637a4a4e02,
                0x7361d986da8d88509ca07106c401000341f87639022ce9b8]))
              (.leaf 3915 (packHex 0 [
                0x40000000000000004b9f6553cb4cdfb5a927a031800a7,
                0xc86020003bedb06f2a486df081020002d323b987572b03bc])))
            (.node
              (.leaf 3916 (packHex 0 [
                0x6000000000000005e6e47a0093fd0,
                0x69f786216416580b1528e08007daf98c51084b80288000f,
                0xd04040013718184aa912f3a0c083000b98781109d461a27c]))
              (.leaf 3917 0x30002821dc5385a235764)))
          (.node
            (.node
              (.leaf 3918 (packHex 0 [
                0x200000,
                0x5ca3fcea39ea85a505c2ba43130176412fb948020,
                0xb4b1f4bc4949a947800018a182000a6c8a45d886ae3a6c]))
              (.leaf 3919 0x111f4bb93b3ef05e9e))
            (.node
              (.leaf 3920 (packHex 0 [
                0x800000000000aeeb4b6a44a90441e5,
                0xf9863d232c46504ade8100c00000000000000240d4fce2f7,
                0xe45278dac6c06f80197f8c08000de3783b7dc87ad0a00004,
                0x5430400108de2e4b053f4a30808400413d67391caf1d7ade]))
              (.leaf 3921 0x42b67bd018397a598)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3922 (packHex 0 [
                0x1000000000001078f24519e3f,
                0x9768b09be3b58c6110411bd1a40200028db9aa5916bbfd56]))
              (.leaf 3923 (packHex 0 [
                0x80000000000003d21dcd20af,
                0xac8e5bdbac53875082e053ad83810008071b26277184fb1a])))
            (.node
              (.leaf 3924 (packHex 0 [
                0x1184c6,
                0x11854834a713840015a00430030100054ec67a649c895692]))
              (.leaf 3925 (packHex 0 [
                0x21e56a,
                0xe09d01c7faa00860110002c9e2830007f54a010cd23671c2]))))
          (.node
            (.node
              (.leaf 3926 (packHex 0 [
                0x20,
                0x62dc4c693c22ab0a7c000a5a2010015ee5d3afc796412d2]))
              (.leaf 3927 (packHex 0 [
                0x1000000000009233b8cfffeeeed04b4f585d2e3c85a,
                0x18712b6101c00000000000028b66e8ac0b5e4010822c1e43,
                0x4037001f5bf1c30000000000000015036a4dc63f2f488f64,
                0xa2810d004584182810b776019a82883630c00520009a1142,
                0x1396c160bbb655dceb0000aa88100078542ea315643b3f,
                0xa82080023f7cb151a1af3bca40880002e5b89c1199b3c1b8])))
            (.node
              (.leaf 3928 (packHex 0 [
                0x80000000000000,
                0x7fa5175109b5a3b161feee12811100712f0e0c1192cc151,
                0xcd9607799f00268004580a0800326a9ed04f54165a980001,
                0x54304000115d2560103b8d1c40840002f7fcea412cd51fd2]))
              (.leaf 3929 0x307580f65d9ee52ea))))
        (.node
          (.node
            (.node
              (.leaf 3930 (packHex 0 [
                0x300000000000048389e7e05d24e57cb67,
                0x408f12015d410ed50804014af4ba4e2a0f49c39c012c0021,
                0x4c502000a1ffada2cae11bdac1030013ce3eb828996320b6]))
              (.leaf 3931 0x2cc670b1fe671526aa))
            (.node
              (.leaf 3932 (packHex 0 [
                0x40,
                0x2b984aa20c90bb52140006be20300034469d08d3995e324]))
              (.leaf 3933 (packHex 0 [
                0xc000000000000001d37555cd93564b5894546050c017a,
                0xf46080029640c8fcbbd9380241080004685e0c2b18b4aea8]))))
          (.node
            (.node
              (.leaf 3934 (packHex 0 [
                0x20,
                0x11dcab3e2d9231976c00084e2010006105ec3ba2ec4a3fa]))
              (.leaf 3935 (packHex 0 [
                0x101f3c,
                0x619d6c3a37a193a00a400136a28100039aae854e4ae69fee])))
            (.node
              (.leaf 3936 (packHex 0 [
                0x400000,
                0x207c53a858b4c3cf60bf7e7d97228360c4cad449040,
                0x41174485dea72539fc00031a20400056e97fbf92c0927bc]))
              (.leaf 3937 0x2bd63f4e2bc612a46))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 3938 (packHex 0 [
                0x20,
                0xac5c7178253f0733dc000c1c20100026fce4aef897a4d84]))
              (.leaf 3939 (packHex 0 [
                0x200000,
                0x6bce5d778eb8770b864c850a60a2c04be987020,
                0x12c517ffa1baeb3d580000c4182000400d16e3e065b5ae4])))
            (.node
              (.leaf 3940 (packHex 0 [
                0xc0000000000000583b3648768b325,
                0xfb323dd215815480a39e0e1000e5781a809324c72c88000e,
                0xfc408002afff34138768da62008700025d8125bb4da26ffa]))
              (.leaf 3941 (packHex 0 [
                0x600000,
                0x97a214cef43d969bc7963507e06d80273807080,
                0x63bad3f4a893d5143c00008e1870003414d78739a9d7332]))))
          (.node
            (.node
              (.leaf 3942 (packHex 0 [
                0x200000,
                0x2df72a86f416aa229a96ab082072802a2fc7020,
                0x144dea81a9fdc0c7b40000921820062c592577b91cb9bb2]))
              (.leaf 3943 0xe4e94b03814acaff0))
            (.node
              (.leaf 3944 (packHex 0 [
                0x100000000000058,
                0x4bec60cf62ac1007e9fbefa314438045f19101ad159e3b9c,
                0x12be9f4223806c0018390c10001d9e4b80823e97ba080004,
                0x3030800121090ba86ea5c90e00880003fc0a44aa6457c8f0]))
              (.leaf 3945 (packHex 0 [
                0x1b65e8,
                0xa36e086eff04cd4019c00597c3010005c938292d7c23a7fe])))))
        (.node
          (.node
            (.node
              (.leaf 3946 0x10004df1f197d92a31ffc)
              (.leaf 3947 (packHex 0 [
                0x20,
                0x8050a77e1c54be8340004b420100025a80b2252f1d8d16])))
            (.node
              (.leaf 3948 (packHex 0 [
                0xe000000000013ba448c6d759e653ba6ea837634048d84f7,
                0x11101800000000000006422397eb9b49dd3e7d93ec28026b,
                0x1174d1c2b0832e4dc835376459dd00a4001eaf142000976,
                0x1664df5f96c7af0001af8810001c6dd85e58fda1c9400001,
                0x78308003c102d6fc4a85b1f1c0870018308ad4ba4ed371ce]))
              (.leaf 3949 0x100293c3c9fd95daaf122)))
          (.node
            (.node
              (.leaf 3950 (packHex 0 [
                0x100156,
                0xe62c29cd23571a2008e000f36281000a4fb8e1a66b743854]))
              (.leaf 3951 (packHex 0 [
                0xe00000000002724,
                0x6874c5d129278af88dd4ea3cc5a7071eaa90180000000000,
                0xb3ed823f386aa381afbbfbc2e02e9017c661c28000000,
                0xd8d6ce9c4f49ae66eec380c00027b218200134f,
                0xf71a70be14d891000212081000a4802e575852a81ec80001,
                0xb8308001e6fdd49c936267bec0870004550ce78373477572])))
            (.node
              (.leaf 3952 (packHex 0 [
                0x200000,
                0x16471590c27795d810040a988f21c3450489c3c9020,
                0x473e9768f5035b1ec000304202000686cd019f0f66ab6e]))
              (.leaf 3953 (packHex 0 [
                0x8000000000000507e03b2c6c,
                0xb31c0c3b9e0d89a0bec09ccb240100067f1dcfb5fa17fb0c]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 3954 (packHex 0 [
                0x103091,
                0xf9cc5c2cddfc90400b600172e281004dd522f73c6dafa98c]))
              (.leaf 3955 (packHex 0 [
                0x180000000000,
                0xb3d155168caf8ad340f33cdc3903f002755b1c28000000,
                0x8ad34056b816aacc99d280f7003c63182004df2,
                0x24a1d1b8166ea80002e5880c0066929c55ae1ee06c900002,
                0x383080055bbd36f8988581fe41060002bfac51d41e8aae34])))
            (.node
              (.leaf 3956 (packHex 0 [
                0x10000000000000002444a1,
                0xd7070396fcc79eb01bc00656830100227a9910ed2e6b5fce]))
              (.leaf 3957 (packHex 0 [
                0x600000,
                0x237ad2fd189389fa0e87873710412f80d63f08060,
                0x6d305a558bb199958400014c186000b5f3424f7a3b2036e]))))
          (.node
            (.node
              (.leaf 3958 (packHex 0 [
                0x200000,
                0x1d348ffd7c199cd9af952d045198237425f5c08020,
                0x56befd32f33ce8a400022e1820004ea7c9d71f4f5a1be]))
              (.leaf 3959 (packHex 0 [
                0x1b484c,
                0x86ed236392b57c20130003636281000642c725f9d2b4bf34])))
            (.node
              (.leaf 3960 (packHex 0 [
                0xc00000000000352,
                0x2cef42da4c86d51f541b9e29c35982fa3f10140000000000,
                0x8c37d656270dd7b5efff2c0c0003f1b8c10100b752e1,
                0xcd61b15f0802b0005398a0c00562652cf14098076980003,
                0x74306000e38dcecca810a0f7c10600067d4e2376b7d65ff0]))
              (.leaf 3961 0x46667ceb9fb74d030))))
        (.node
          (.node
            (.node
              (.leaf 3962 (packHex 0 [
                0x60000000000023d967,
                0x8ff84d43bc4290da5e719e244027649080a0000000000000,
                0x13213b25d384a4880b23a661100f7005ff88e1027ea69936,
                0x45effaa018803480074e8a0c01bba7389b804b52ae680004,
                0x7030600185cf5bd359ee8c3001060002e1078cc022741e5a]))
              (.leaf 3963 (packHex 0 [
                0x600000000000a245ed,
                0x729ee03ee5dd06ca1b71da2b9c35a11880a0000000000000,
                0x7c9405235178c47166af86130120807c1b8e107283522fc,
                0x611fa3759c003b8008f98a0c003c11c504f271c14cf80005,
                0x304060030ffc83c20479cc104106001fa147dbad57427ea0])))
            (.node
              (.leaf 3964 0x4f4edaada311bd3dc)
              (.leaf 3965 (packHex 0 [
                0x240000000000000052d5d5db7d9,
                0x505b5404d40bd003d548c1800a2ff94af88da55ddf80007,
                0xc840c00368460fec0bfb829f408b00045c44e575325143b6]))))
          (.node
            (.node
              (.leaf 3966 (packHex 0 [
                0xa0000000000007bb8dea6bcb4e9d23,
                0xb34a17e1f8241818a371010000000000000000fa1425e5d3,
                0x47dc245a10406780169f8c0c0024499ed0884b45e150000a,
                0x604060005bfb60e183bf14880105000a8bcbe054fb017b8a]))
              (.leaf 3967 (packHex 0 [
                0x140000,
                0x3c663f468a445d395b79720c45406c4060df72020,
                0x37f422bb06f7c2c97f467811f004db4181,
                0x800bb4abb25c643818200001f2880c007824c412bee4257f,
                0x2820400009ccdededbdb0d4dc085000301d774d29ffcca92])))
            (.node
              (.leaf 3968 (packHex 0 [
                0x140000000000,
                0x42bb154efd8082567d613d07be4506c4899cd51224000000,
                0x2d625d2d8d72ebf797b39745c45052503d5be204000,
                0x6cbbff74b9e7af565a9e8b84503e80187a838,
                0x79a08f3a826543ad70844017c004e2030600ddb548d91e09,
                0x50a0b40090000f94285000e002a905aed1cdfbc00018d102,
                0x800000e18ae75736853b0000278614002f825fd727c88c6b,
                0x7820a0002ab2c03cbb826bd9408a00093021193054afb394]))
              (.leaf 3969 0))))))

/-- Kernel-checked Algorithm 1 certificate for `3906 ≤ b ≤ 3969`. -/
theorem certChunk_061_ok : ∃ node : CertNode, verifyNode node 3906 3969 = true :=
  ⟨certChunk_061, by decide⟩

end Papers.arxiv_2406_06191
