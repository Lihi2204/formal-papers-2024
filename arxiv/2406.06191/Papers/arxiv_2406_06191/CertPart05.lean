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
# Algorithm 1 Kernel-Checked Certificate Part 05 (`642 ≤ b ≤ 833`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`642 ≤ b ≤ 833`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_010 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 642 (packHex 0 [
                0x280000000000c1efb24f2,
                0x90a29b73f5ffba8081a1f62f483d5ad0b080000000000000,
                0xc6b00051cb73eba40e77ea1080e90056d8900c2cf48f0b8,
                0x6498f677f080238003d70c08009bcbcd26c99d7d12780001,
                0x5c306000c2f1b47a44c5d88980850002f2398dee478ca0d0]))
              (.leaf 643 (packHex 0 [
                0x1007ab,
                0xc1a8c35af1f695600ac001510301000211d8bf7a1d5d5228])))
            (.node
              (.leaf 644 (packHex 0 [
                0x80000000000001,
                0x9266d6c474e7601370f1ec618c19b80e052920c397025b07,
                0x11ed26cf5b80368007d30c08004bea1155e7e03ba8300002,
                0x2c4040000ed8d3bae30313380084000cc7fa461d8ed0e48a]))
              (.leaf 645 (packHex 0 [
                0x900000000000008d99e042144afb4eb7b,
                0x2dcf13e1908154344a0c0981818e1df4c28d7e44015c002a,
                0xdc60a0035248fa0c1160598d410a000a49edab101f336c9a]))))
          (.node
            (.node
              (.leaf 646 (packHex 0 [
                0x380000,
                0x11e9c81e2c1ff76ecced130be8c010381060a45060,
                0x11d9ee04d7e570f8a189c0f09808fc03dcb8,
                0x80a6f1d4d3226a61a3112ac07804f800e928e1000892912c,
                0x82e6c826480160001b78a1002d55960af654d547e480001,
                0x9c4080022ef8eeca30dfb70cc10700026d8d68a4375a87b6]))
              (.leaf 647 (packHex 0 [
                0x200000,
                0x3ebd521ac949b6a6a5578f909c09340402fc8020,
                0x2977d87b2e93bff9a80000d22020004043e3efb01b02422])))
            (.node
              (.leaf 648 (packHex 0 [
                0x40000000000003270,
                0x8ad08ec5879be7d9067510813540dd0c090659177ed18dba,
                0x4ed0523407404a800d038e0800523bcb7a7e9209fea80003,
                0x104040024395a17ca6004d0700840002fb7ebc0889e6bd4e]))
              (.leaf 649 (packHex 0 [
                0x8000000000000002c4cffc08,
                0x99e5be7145f2831026600ade2401000225046ff24e25123a])))))
        (.node
          (.node
            (.node
              (.leaf 650 (packHex 0 [
                0x500000000000a6ce559e5bf05d368a28e0,
                0x6878e9154219b2a2509000000000000559f43eb3b1899c30,
                0x1463e750f010dc0b001491000000000000000fa57ff16b80,
                0xbffd2cf87e20f80d5804b57901c0000000000000007c5107,
                0x87b927015825a1c1000a90020401c300824a95f69bf850f4,
                0xe500430006e7182800dc10c367ca9445eb9001a00017a142,
                0x800999aee8b6186af9030000280618013d25d09f985fca2f,
                0x5020a0018314c7f7f5b4c8b3408a0002d1630f6bb8e11bf6]))
              (.leaf 651 (packHex 0 [
                0x50,
                0xb9499a57926af4a1dc82d5f0d40e2c083e9c,
                0x908da2c402bdf868b2a36c408405880116d0e0c00507bcec,
                0x876b773c8b00110001268a0c001c1acb9908d1509e280000,
                0x98306000497327fb58e45d9ac0850008ba8a9b094ed85e2a])))
            (.node
              (.leaf 652 (packHex 0 [
                0x1000000000000001ce7472e24,
                0xab7696a428984103920151324020003d2ca2b9e8274acfe]))
              (.leaf 653 (packHex 0 [
                0x3000000000000a90451205224,
                0x186baf7fecbf8b50ef20e4ade50600114dfdc28abe94d2fc]))))
          (.node
            (.node
              (.leaf 654 (packHex 0 [
                0x200000,
                0x1566d81f5385f3d4eafc304a033c00b4fc7020,
                0x2ef89019fcdabfeb840000581820008008ec2070931d912]))
              (.leaf 655 (packHex 0 [
                0x200000,
                0x13dcd0410a6123b62499f38d10612fc0d6bc89020,
                0x43f532cc2950b1e0000182202000539dade0dc5963704])))
            (.node
              (.leaf 656 (packHex 0 [
                0x50000000000000ad58,
                0x3f9c51bd20d57dcc6b30ee10bc0add5c9080000000000000,
                0x3035ad1c43bc502be1e8e0900650015b98e0c002cd1e1c,
                0x9e878695b4801300015b8a0c0067943cbd7ce5dcee580000,
                0xac306002277a85e65696fc54408500033b87d3528447ea9a]))
              (.leaf 657 (packHex 0 [
                0x300000000001053ab41e6aff05d418c1060e71c,
                0x28682f3938a040d4cffe99d9c530773ec01e00048e06020,
                0x20c5a6ef159762e91400003818300028941fd61cf7f390e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 658 (packHex 0 [
                0x50,
                0x1a27b8147b868faa9cd873630d00dd007e688,
                0x908c97c0b5d5e8593cc53200800570010d60e0c004c66cfe,
                0x2816577e4f801100011f0a0c0017b1a0aea8e194bbe80000,
                0x983060002bf659f5e96b8c01408500061a54f60a6a38540e]))
              (.leaf 659 (packHex 0 [
                0x280000000000a085d2747,
                0xc758c62cf13ab61d81a1fe30683fcee8b080000000000000,
                0x610edf0f4929fe5ee8ef2a1080ed005989100c33ba89c34,
                0xcb33228c6780240003ed0c08001940dd1de9d0de1ef80001,
                0x60304000ad126c77a05daca2c08500029610bb80c1aa4d72])))
            (.node
              (.leaf 660 (packHex 0 [
                0x600,
                0xdda8cd9921f8c52891bf708ff1c428e4302a28a,
                0xa0000000000000e76a11a3d484283add078fe12c1198077,
                0x44901110be8e15a8d58833e50003c80093a8c0c000d9c56a,
                0x5437ca4b03800d0000b68a0c00155ca3a3943fc372a80000,
                0x70306002e34e45f48904ee6f80860002f9b44241beb17462]))
              (.leaf 661 0x30002f3352b777daa4f76)))
          (.node
            (.node
              (.leaf 662 (packHex 0 [
                0x200000,
                0x5d8bbba83d8485dda9a6cc5914c1a9c178a0ca020,
                0xa9295ebe667233f200001fe202000271ddebd3f8870022]))
              (.leaf 663 (packHex 0 [
                0x2400000000,
                0xe758644f2171c1d59b389b404c0e9281dd22d2b3658800,
                0x18ae38263d0f8352394bae75f114148c0f4bd09,
                0xe00000000000000e05db4d444f248d5935c921000e28052,
                0xe110180000000000000006f553e54a82c25ca21f240f009c,
                0x1c111c2806054ef2aa21ba7fcf400350004c01428012e6,
                0x799b84fedefe370000668814005b36a2f4c02b4a65a80000,
                0x8830a003db45b11ab104e8ae4089005a7dd693dcc910bc56])))
            (.node
              (.leaf 664 (packHex 0 [
                0x200000,
                0xf2e392d61c95df7cecb6620d14c1a80175ec0a020,
                0x3223c6da9102ce53c40001fc20200023d401eb1e725170c]))
              (.leaf 665 (packHex 0 [
                0x80000000000001,
                0x9f099e5a1bbd96eb7f521e1b01cf81118c120c9a34fba28,
                0x47fac7353d003c0009118c08006517839053e875f9680002,
                0x6440400036be08dcf4dd954bc084000245bc7f8e528dbc6e])))))
        (.node
          (.node
            (.node
              (.leaf 666 (packHex 0 [
                0x200000,
                0xfece8a0b1ca6e8fddb2a10660514017d148020,
                0x156842a3ecc5cb4c800008018200087eb0c16661a1545e]))
              (.leaf 667 (packHex 0 [
                0x200000,
                0xcc97de669b6bca1679f66109608c003b24c8020,
                0xc1bc3d7d334f008e00000ca202000364856ad778d0790e])))
            (.node
              (.leaf 668 (packHex 0 [
                0x400000000001250d3f60098f9e9104056932f,
                0x8f216741c28b8506000000000000000d853d663d77dcca93,
                0xeae105a0460012a4c808001a0e407087c994349c006c0006,
                0x2c508001927cfc59020dcde381080002ed6c82fa70c7f4de]))
              (.leaf 669 (packHex 0 [
                0x18000000000000048dd41177f,
                0xb6549ac3d5ae84603fa01933c403000273286db58a617c48]))))
          (.node
            (.node
              (.leaf 670 (packHex 0 [
                0x29703eda25488ffb8a61604002b80087307020,
                0x48bf34504898e7520c00004c1820002c8f78141c33e1b98]))
              (.leaf 671 (packHex 0 [
                0x200000000000306a7fcd706019e6f9418755d,
                0x8f717221d976e503000000000000000cab749556278b3199,
                0xd78f05c047801358c804002400008a4f032a281c006c0006,
                0x505040002ad2c9ecda3db73f410400023734cd0d009c3204])))
            (.node
              (.leaf 672 (packHex 0 [
                0x700000,
                0x128c56d2ab5970c849a8541508d312941488f850c0,
                0x2d3b26fa37f6802ddbfd1370a60a1804af28,
                0x914b9e269a0ac30a1a013fc0800578011188e20003a3e568,
                0xd3817dfff700178001f30a2000c8b891be2c8e9e85a80001,
                0xc44100066073ede8987c3777410f0023783c7abd42fe0194]))
              (.leaf 673 0x1000ae3668e229f19ad00))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 674 (packHex 0 [
                0xc0000000000009e0e7108916a97803b2e3c8625c2,
                0xe7825911141400000000000001d89b2a86b1bf208ca0c5ac,
                0x1b015f006cc5202053eb4b84e3fc0f3f49b00530009d7181,
                0x800f510ad032fd337018000071880c0014a791aaa7d19a5d,
                0x18206000097f73d86f2b3f18408600023a7cd9b958c579aa]))
              (.leaf 675 (packHex 0 [
                0x300000,
                0x3501e562062035b4acc7b36bfc0d9121ab8259cf85,
                0x8b0000000000009943cbeba642d821faf745d31381840142,
                0x824a140000000000000fbd7be28c2a0d6e11a0937e160160,
                0xacd51224000000000000001dfb9076ac94fdb45a5aec19,
                0x13f005c9e20427a0bc63417146909d6d01c01220031a238,
                0x7040e072525bb5ae0fa080082000d4c30700a5a5dd6ffba5,
                0x5d99f6003a000390287002c3c635770271ab43000007a103,
                0x5948c23b38915219000010061800248c7a76f9a45dac,
                0x20c00109881e37575b25ab008c000263d3255877d7237a])))
            (.node
              (.leaf 676 0)
              (.leaf 677 (packHex 0 [
                0x300000000,
                0x33ffa638bdce8b6dfb924210140d9121ac225b4be58a0,
                0x4944b392be31ff626aa57770b00b04056960,
                0x91095aa90f9ad97c8f839f0070048800c6d0e1800691fc09,
                0x644ed26d78000e8000e40a180069ec13f0b5d812b4900000,
                0x8030c0008c50d90704e88f2b008c000435b16fef79eea0cc]))))
          (.node
            (.node
              (.leaf 678 (packHex 0 [
                0x60000000000001e8cc,
                0xd0ef9a97bfbe59709a512e175012e050a0a0000000000000,
                0x133f79ad4ff7286fe6f84e0d80b000369990100c236c4f6,
                0xe2ab5a2ac00298004ef0c0c0020ede34fb8da42f9900003,
                0x9040600a38b33f8cb51acdb14106009c28511276799ac0d6]))
              (.leaf 679 (packHex 0 [
                0x100028,
                0x1b7a02dc0621bc400420004542810004b72e5cd5cb23b64e])))
            (.node
              (.leaf 680 (packHex 0 [
                0x700000,
                0x728e214049ecf9832268d383d8d412b614c78e50c0,
                0x25ca60e2de9f3cd77b18d630a60a2804bb0c,
                0x8157d4e1a871ad266ed748008405800113b0e2004c83d248,
                0x809e3bfb7a80178001f60a200098109edfd0ddf9c1d00001,
                0xc8410004e23daf2fbdfe13c9010e0003b52a389d5c662be6]))
              (.leaf 681 (packHex 0 [
                0x1076b8,
                0x5222ff05e5d692a00f000249c3010006270cf44c163d9ce4])))))
        (.node
          (.node
            (.node
              (.leaf 682 (packHex 0 [
                0x3000000000001289be62c531b074776a6,
                0x21f91541b5818a4c0a0404a069f039b5aec4d1e80170002f,
                0x24602000ea201d620de9bfe1410300030c1bcfed93e834ee]))
              (.leaf 683 (packHex 0 [
                0x200000,
                0x17290932a742e97e63d0aaf0aa0a840502c89020,
                0x95b7914491f4440ec0000ea202000d955447888c177614])))
            (.node
              (.leaf 684 (packHex 0 [
                0x40000000000060d311cdfd040d382d295f758,
                0x8f516d41cf28e506000000000000000ac417800b0946870f,
                0x96b905c046c013040708004262fe5eb3b9de2b4c006c0006,
                0x3c508000919966dea38be0a041080003509cc32e72fecbaa]))
              (.leaf 685 (packHex 0 [
                0x300000000000003d6a1af4c6a,
                0x40a6ffaf91fc85c05d002f5ee48700049cf6dae9cdcadec6]))))
          (.node
            (.node
              (.leaf 686 (packHex 0 [
                0x100138,
                0xf9504a7d4bc2584003c0003aa2810003d5e2506570210446]))
              (.leaf 687 (packHex 0 [
                0x30000000000000095afd49a70e9ec63c6,
                0xe31709008540365b080400125fe0a90c4d97b7ec00a4000c,
                0x90504000b0f45330f9cc310b81030017a31f49768b6ad182])))
            (.node
              (.leaf 688 (packHex 0 [
                0x200000,
                0x6e3e4095b4930d42c756d06204d0015dac8020,
                0x1bc94b0ad1e9f9a10c00007a1820002eefae04687478f30]))
              (.leaf 689 (packHex 0 [
                0x8000000000000c39af8b0907c1db8d8a012,
                0x6711a151c0fff8c90e00000000000000b04b67569b68c3c2,
                0x2889661040e78056211018f4d30a962253d776df880f009f,
                0x1cfb1c2803334220f2fd05d336600360004e01428017c9,
                0x6f912ff52645f100006888140188878c1bac97b4f6880000,
                0x8c30a000a9d3b3f2c92f853a4088000244dc3c30f4ed431e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 690 (packHex 0 [
                0x180000000,
                0x4d456d122fce73eb838fdc68a240e1261d862c6dc05850,
                0x3dd4705aaa233088c72c17f0bc0bf4063384,
                0x9091eef3b02afb6704c585407804d000dd90e0c007980359,
                0x862c1811f6800f8000f70a0c0017fd3910a599257ab80000,
                0x883060007951bd4b9b2b03b74086003cf41abbc6cad0b88c]))
              (.leaf 691 (packHex 0 [
                0x800000000002249f49050c36,
                0x155ac676c6f38d2127a1457665010061ef64632fc17fcbf6])))
            (.node
              (.leaf 692 (packHex 0 [
                0x600000000000cfabd06a615ccd366b9d6ad5b1d,
                0x2a78334d90a083a185446b05a63a5619001f0004ccc6060,
                0x10c66f7da3fbf983fc000038186000366216b176aec729a]))
              (.leaf 693 (packHex 0 [
                0x9000000000000012d6938f7b00a91dd82,
                0x222b0ac0a90050e3490c00d15c4b44d30c7e896c00c40010,
                0x6050c002c8aae47ae5df7b0a410b003b0d219bab03ed9652]))))
          (.node
            (.node
              (.leaf 694 0x5d6712af27da7023e)
              (.leaf 695 (packHex 0 [
                0x4000000000000e0871ca1097178262ae9,
                0x22071661d901c0ebca06000000000000000227a60c790dab,
                0x699202d20900660016130e08003872960cd9a7425a880004,
                0x54404009ca7725360e738fb9008400041d99b48ebc8c471c])))
            (.node
              (.leaf 696 (packHex 0 [
                0x180000000,
                0x2d89ff15d1f5373c185bb90ea840e1231d042b2a9e5850,
                0x30d2d4e6da986dfdf7b4e130ba0bc8060d78,
                0x9093dadc01a35429161eadc07404c800d940e0c00211f6e8,
                0x9fbeb6cd8c800f8000f38a0c003221f04615b585fed00000,
                0x8830600038525db2c06ee1fb0086000398733f57c73f34fa]))
              (.leaf 697 (packHex 0 [
                0x800000000000510ca94228c02c5b3b6c6,
                0x701316e1e681d65a8a0c0000000000000010e604d4e2d065,
                0x996425b60940688016db8e100065a9621e2845b78d380004,
                0x7040800134ab17fe7b28fff640880005923f043a977d038a])))))
        (.node
          (.node
            (.node
              (.leaf 698 (packHex 0 [
                0x400000,
                0x331bbd72bd1a3e5e08855b07a06880244188040,
                0xa6963cd2b22ce4de400009c185000259f86c07235afa32]))
              (.leaf 699 (packHex 0 [
                0x3000000000005c3277f8b25dae148a02b41b71b,
                0xe280c2e8784a04217945b2ca67659b1f3801dc0047ec6020,
                0xcaa97ee87c5134dac00003618300049f391721b7012786])))
            (.node
              (.leaf 700 (packHex 0 [
                0x4e8e3cf901e3c05f50c96048031c00a9247060,
                0x5710e2c11656c63740000541850002d2104a153fd141ce]))
              (.leaf 701 (packHex 0 [
                0x400000,
                0x3cc3b505e6817e59a939f030c40cc006eacc9040,
                0x14c270f061759b5a9c000112204000774f28ff675ff6b26]))))
          (.node
            (.node
              (.leaf 702 (packHex 0 [
                0x5000000000033c80ada6ea8bfcce43a33f,
                0xb6d8f416c81cd77a5090000000000001a970c9c460b3430f,
                0xf340fa70fa11ec0c305491000000000000001cf6f2c5d2ae,
                0x832dba294f21000e180526b101c0000000000000010b64fe,
                0x11ef416b21c0c1c1080b10022d41c30101838e1e1a165eeb,
                0xed004500075c18280117817a96a09e89f64001b00018e142,
                0x8012df53785d527e05fd00002a061803e1d14eb9268104a9,
                0xb020a00389cecde44e641301c08a000369c08f07352ec36a]))
              (.leaf 703 (packHex 0 [
                0x3000000000000890a97939e657b9444e7,
                0x9d8114e1abc17ba00a0409faf67166503a2cfbdc016c002d,
                0xe4602000660ee53d176225cec1030004837b4c1f518a4452])))
            (.node
              (.leaf 704 (packHex 0 [
                0x200000000001843dac43c6d4f674255895ec8c0e,
                0x1241d4a2bd8ce586000000000000000ebebe34d37fe66718,
                0x34b30680558019ee88080002b3dc6a33351eb8b8007c0007,
                0xa8508000b02a9e40d8e13391c1080003302ae435db447b9e]))
              (.leaf 705 (packHex 0 [
                0x300000000000001efecddcac832d8e089,
                0xc1d30a80a5004da1c904003bd76cd7ffdad33f7c00c0000f,
                0xec504002afc1b50564a8207e4103000535debe45815d00a4])))))))

/-- Kernel-checked Algorithm 1 certificate for `642 ≤ b ≤ 705`. -/
theorem certChunk_010_ok : ∃ node : CertNode, verifyNode node 642 705 = true :=
  ⟨certChunk_010, by decide⟩

private def certChunk_011 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 706 (packHex 0 [
                0x400000000000030a76cbe936a36ae9d06,
                0xab4f16c1e301d0cb0a060000000000000003a44d16a1c9f3,
                0x43d2ed160940680016a48e080000a2ad668493cd16580004,
                0x68404002082933c4b1cbc280c08400084f7a2d884e553c00]))
              (.leaf 707 (packHex 0 [
                0x5000000000000591a9,
                0x78a2af90cb85c4d722f11414780f355c9080000000000000,
                0xe72ea49bf11e5910d91e60a0077001c5c8e0c007ad5c34,
                0xb9be7a47d300158001a70a0c002d0baafd7bebaea9580000,
                0xc4306000d398062edaa0d4e800850007241b9c6c2daeeaae])))
            (.node
              (.leaf 708 (packHex 0 [
                0x200000000000c15e5f36f8ec8dc22e448a600,
                0x8ff18321fe45450300000000000000067f6d1799e8281edc,
                0x6b7b05e04a00146b48040015e914effcdaa4ef1800700006,
                0x88504000a702355432863dc541040002248490e2dd705756]))
              (.leaf 709 (packHex 0 [
                0x100000000000000044da1394f,
                0x7c60c315c1af82d0224008fea38200063221a9c416a1bd2a]))))
          (.node
            (.node
              (.leaf 710 (packHex 0 [
                0x300000,
                0x90d655d43099de8ad5d4e4d7c90418e4216d945050,
                0x114b0811f74950aaabc6b210aa0a5c04e370,
                0x90901fb74097000786663e806c045000b700e0c00abd8fa1,
                0x1b857641f1000e0000d60a0c00276add2d6839176f380000,
                0x7c306000cded87ac8611f73340860002438bcd859ef719b6]))
              (.leaf 711 (packHex 0 [
                0x90000000000022082def30897183cb,
                0x5eb4e131aa259429d5f0a1000000000000025f21f65dd888,
                0x68f23d17aba19c1b380f69a121c00000000000000bd39825,
                0xf56f19576614e7c19013b005ad9203065a40f7f2bfb54391,
                0xd500720010bc182801a0a28793f9ff480de0029000315142,
                0x80468913eff5e5b4a20d0000488814002cc04f453c0858a4,
                0x1820a0004a7cc3e215ef5f2e8089000269ac66a9f4354750])))
            (.node
              (.leaf 712 (packHex 0 [
                0x50,
                0xd4748da343f567843b4eac90c60cf8071aa0,
                0x90933176be45cecd6430e0c07c052800f6c0e0c00f9e049f,
                0x6a567b6a9e801000010b8a0c0033f37117552f59e5100000,
                0x9030600027b4a1f49bc804da008500039691b3260403fa8c]))
              (.leaf 713 (packHex 0 [
                0xc000000000151db336ee434e14c52946eda2c0f14021,
                0x2e35f99658283d524307415b468ccaa03e029c007de87020,
                0x30c9446360b3b14ec000048183004ffab3b00099572a62])))))
        (.node
          (.node
            (.node
              (.leaf 714 (packHex 0 [
                0x50000000000035152b,
                0xd911b04680bdeb0647b1862154223ec4a080000000000000,
                0x22affbca4088f5d5d6473e0d80af803646900c0214ae461,
                0x155aa9f027801c8002b00a0c0052123e606e3d8a00400001,
                0x1030600205c9d38157623a6280850004651cbae42a670c96]))
              (.leaf 715 (packHex 0 [
                0x3000000000000000d71b4c527e3c40e37,
                0xf1e30660530018b40804002038bb68411253a4c000780007,
                0x685040002eeb921cdbb6353b41030002de9fb00a7a9e55f2])))
            (.node
              (.leaf 716 (packHex 0 [
                0x1000000000000000082cec5e6,
                0xbe5534aaf3181d01300035e238200021335af463a8658cc]))
              (.leaf 717 (packHex 0 [
                0x6cc1cd09163d5905147ce04402e80097a87080,
                0x24c36c70f7d4055e200000501880002b2bc4290f46e273e]))))
          (.node
            (.node
              (.leaf 718 (packHex 0 [
                0x800000000001288af6270860,
                0xedf6a31d06c08af0e560d549e501002eeab5e76dbff8443e]))
              (.leaf 719 (packHex 0 [
                0x100758,
                0x1699d1bb35eba08007c000c263010006935859146262ecb6])))
            (.node
              (.leaf 720 (packHex 0 [
                0x800,
                0x10096fc61a2a14c7ec519a43931ca29a431a6c8a,
                0xe00000000000009bc3383acb80bd2e0de59ee1901a380e7,
                0xcf121800000000000000160d1111e84a644a3a31b4160108,
                0x43a41c281d09c5363111ea80c4000530009de182000ca8,
                0x561bc2f07f0cab0000b80810011a302dce506f33f8580000,
                0xd4308000f7716a212e27b13e8108000206825a9f97bc5f50]))
              (.leaf 721 (packHex 0 [
                0x8000000000000011b65f53a2,
                0x8f7c778debca848042a01b3b64010004b481253ae81aabb2]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 722 (packHex 0 [
                0x200000,
                0x235b4e684cd5ca8cc7d8d06004a8014b288020,
                0x438576d9524b490f1000007618200055f6333b54c49176a]))
              (.leaf 723 (packHex 0 [
                0x700,
                0x17f37590804e0efb00de2a28b12e173412bc40a,
                0xc00000000000001551b74a7a3bf329a986cda0f80d7804c,
                0x5c1014539b4ff2bdf2dc6ab84003e8009b98c100037574c3,
                0xcbd7794d57801200013d0a10006fe0b5c253df8af7080001,
                0x40308001380cba721535f6d8c1070002586438cbed422e80])))
            (.node
              (.leaf 724 (packHex 0 [
                0x10000000000002b8a2f0db817,
                0x99b37e0978048920b1408ac0648200098ca41ec6137b5d88]))
              (.leaf 725 (packHex 0 [
                0x78000000001443604bad3,
                0xc58b964de16194e78212d64f4091190cb180000000000000,
                0xbc991a78a5b1390ed3fd95e16015f00ac3412242a319a1b4,
                0x77d3368f4700308006628c20041a125fa1638a4b48880001,
                0xe4410002444164ae8f43c2a1808f008e9e7f3d33bf509cd4]))))
          (.node
            (.node
              (.leaf 726 (packHex 0 [
                0x1c000000000151bf58434dd4f,
                0x46a553464cd040e92e1eb22f67d858600000000000034ecc,
                0x2e76e274cf960ea24fb0e20f840993f090a0000000000000,
                0xa13b6401a39e469df553a0a807d001ef60e10032df7a2c,
                0xc8f9de3a1c801f8003208c0c0064d1be506359ad0eb80002,
                0x84408009fb86eb0e0989aae38107000a9ca481999603d7f4]))
              (.leaf 727 (packHex 0 [
                0xc0000000000013a26e742aab82941c840f60e2803,
                0x2802b26614140000000000000085147d0cac000e1976bde4,
                0x1c01780079d32020258d3d6dafbf17da80b0057000abf181,
                0x8044a61def0f3315a7a2000079080c007fb9873ae7581937,
                0x58206000651f054d053c333340860038ca154c6a0148657e])))
            (.node
              (.leaf 728 (packHex 0 [
                0x300000,
                0x1fc0b4c084eca9bb2b24606b2cc0e1231d082b33085,
                0x8b000000000001490ffcd21d3db2c0bf47c7e71481a2416d,
                0xc60a14000000000000126a2187093546603b4087da174178,
                0x80c19092240000000000000056538b1cdb132c71ba887c1a,
                0x15300666e20447c56a4799b9e9c9a02601d013000363438,
                0x70153b9b3a715322189340088000e56306000ea6abcfdb27,
                0x81bc12003e0003ca286000e0dce745e80dfc786000080103,
                0x20153d09a23dd9adcd0000110618006f330cb9ba591718,
                0x5820c0021bb63bf30ee0de3b008c00035695d0f822399548]))
              (.leaf 729 0))))
        (.node
          (.node
            (.node
              (.leaf 730 (packHex 0 [
                0x300000000,
                0x1c71fb036873f7e1acc1b5e2edc0e1231d122b4c5858a0,
                0x220bb0b5251d48ca91668430ba0bc8060f58,
                0x9106d1a47bc96de3ce6c15407404c800d920e1c0ed2c21d4,
                0xca8949e304800f8000f30a18006877bad3e840aa4de00000,
                0x8830c001ad155a1973327707c08c000a0476deedf740fc64]))
              (.leaf 731 (packHex 0 [
                0x6000000000000b415d,
                0x7ef954e15dacff89379140195415ac80a0a0000000000000,
                0x2c7f06e031f9ba741181420e00bc803d229010108c16334,
                0xeb72e50820802b8005638c0c0081ee9ac8171f1ee2780003,
                0xcc4060018c2076435763e345410600025c73c8e15e799346])))
            (.node
              (.leaf 732 (packHex 0 [
                0x60000000000000da28,
                0x4b8adfbef1f902f53330e20f9409a4d090a0000000000000,
                0x6b6050f8acec6c425325e0a807d801f218e1002e93f14c,
                0x4d7e76f429801f8003240c1000c55df858a0f77f14880002,
                0x88406000d08d614039f36797c1060003e3b7c3b6b417ae22]))
              (.leaf 733 (packHex 0 [
                0xc00000,
                0xe27064375beba181cd781dd0b00b08056e489100,
                0x3bb2c02f0db2507afbc0000f220e0002f65def908a226e3a]))))
          (.node
            (.node
              (.leaf 734 (packHex 0 [
                0x200000,
                0x1ef6d6fdd144428a8ab6f04c036800c4a87020,
                0x3689d3e6d1f7b7f99c00005a182000b1a94eae415ab711a]))
              (.leaf 735 (packHex 0 [
                0x700,
                0x1a36d3302eb41da0a172474ab1301770130bd89,
                0xc000000000000015f24baf7bffe1ee07e32f20f80d9004d,
                0x6a10146f8e4084f2adffc231c803f0009d50c10009452143,
                0x9fde8000cf801200013f8a1000317848df9c9c4d8d980001,
                0x44308001c897dc52fc09507b4107000489d71b642b502c80])))
            (.node
              (.leaf 736 (packHex 0 [
                0x4000000000000949e,
                0x22e6983936c7848e88ed12816b0120c2c906fea3b749223d,
                0x2998c99c07c053800fd10e08002fab9d9c19451ea0680003,
                0x744040003b688fc445afe300008400069b1420443cf19640]))
              (.leaf 737 (packHex 0 [
                0x200000,
                0x253433d661329cffba7c3d10be0c3c0672809020,
                0x15437dea94d8cc315c000108202001c02d36a42c93c9e86])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 738 (packHex 0 [
                0x800,
                0x1491675baa213928fcb65694851d02a60331a44a,
                0xe000000000000121d420605b3917503e0267e1941aa00ed,
                0x9a9218000000000000001830c41b561a90fc3ab86c16010b,
                0x450c1c281a3f1d3b3583c9b52810054000a0818200150f,
                0x8b2649059207320000ba88100039541da61f9c8d70480000,
                0xd83080003c21b785ed6994f3c1080008f104add8bc4bcc52]))
              (.leaf 739 0x60fe52a9e94992b68))
            (.node
              (.leaf 740 (packHex 0 [
                0x100000000000003,
                0x99fa19b361a373008954df215414e809eda101868d74a769,
                0x622852b729802e8006018c14013ecc732f5b4e105ac80001,
                0xd040a00016d4127b9e8e9cfc4089000eba8be575f31ff1ce]))
              (.leaf 741 (packHex 0 [
                0x6dcfddc4397daecdbe7aa04402f8009be07080,
                0x2e8b432243dd6e1d800000501880005404f6fc864fabd5e]))))
          (.node
            (.node
              (.leaf 742 (packHex 0 [
                0x200000,
                0x85eba7790c4518824a06ed30c00c6c069c4c9020,
                0x956c6d669a539f35400010c2020004e441b59c2d59e438]))
              (.leaf 743 (packHex 0 [
                0x300000000000019811f11f93f0cd07201,
                0x655710e13e00e7b1890401a8a888f328e29f6d4401280020,
                0xe8602002e071443c3e443563c1030004453e4b8a46330192])))
            (.node
              (.leaf 744 (packHex 0 [
                0x80000000000000,
                0x15028ef583c5bf95c90dca612c11a807808900c181579c7e,
                0x7b8d6fba9480290004dd8c08000249e00e79f574b1f00001,
                0x94304002b54db4e7c98e2dc6c0840002522cd6b4bf8fd52a]))
              (.leaf 745 (packHex 0 [
                0x200000,
                0x3889d3e7fc2dc4a477f1705003b000e1047020,
                0xebe0d47d2aaba20c400006018200038ab6e73ad3280392])))))
        (.node
          (.node
            (.node
              (.leaf 746 (packHex 0 [
                0x136048ef3,
                0x4a08c4c2433b020015200406c3820004197d4a647ab17f36]))
              (.leaf 747 (packHex 0 [
                0x900000000000ae758f486d8aabe32f,
                0x6e92c1f1b627182caef4a1000000000000020c5427a24953,
                0x846eacf33161a41c301053a121c000000000000003b17fae,
                0x23ab7ab54e4904198145005f732030abe84832f91097c97,
                0x7f0075001170182800f943c7acbade9e736002a00032f142,
                0x8016ae74a8976043b3a600004a881400be9cfa470c483de8,
                0x1020a002750945dcb95ee33800890002e735f1143ca86a6e])))
            (.node
              (.leaf 748 (packHex 0 [
                0x4c8cbc36a2407cd68aa9004002ac0082b07060,
                0xe4625828bdc9e0aec00004a1850002dd7aca1f90ecc38c]))
              (.leaf 749 (packHex 0 [
                0x301844,
                0x3aa7cf96641583400960010c6305001dcfaf1a6601611286]))))
          (.node
            (.node
              (.leaf 750 (packHex 0 [
                0x300000000000dc376ec0eca82b36cc86f93bb1d,
                0x22aa433a3d4a04307edd621ba8f5b7bae001f0004ccc6020,
                0x48a128d94a425958c0000381830007b572e134fe6c590a]))
              (.leaf 751 0x21f6dfd26c930ead8))
            (.node
              (.leaf 752 (packHex 0 [
                0x5000000000007d6fb2,
                0x3cf4e7742c1e32f085b1a6251c28fb68a080000000000000,
                0x8e5b98cb30986cd4440c360e40bf003e8e100c01adc373a,
                0x5edf42282a001e8002fb8a080033b7f73c7e2f2f45180001,
                0x20306000f83fd64736ef212dc085000b57be8aa15eacc67a]))
              (.leaf 753 (packHex 0 [
                0x100028,
                0xf7d91f1af32468a0074000b062810002cfd241981cc313b6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 754 (packHex 0 [
                0x400000,
                0x743a73eadffbf1e545ec078f10c13b40e42d09040,
                0x19f49353e84b398c880001882040002b9cc811ea2cdd33a]))
              (.leaf 755 (packHex 0 [
                0xc000000000042f46306514128e5f922e443ce3dc5c80764,
                0x2514140000000000000a2f8ad4494eedc985957ca428826f,
                0x119f22020fdbe42c2287c9ec1d7d00830015011818011f5,
                0x355ef658c8296a0000c8080c003aa3ad0cb221abde980000,
                0x7430600070249d16bb7592aac086000eaa93db8f949533ea])))
            (.node
              (.leaf 756 (packHex 0 [
                0x50000000000143e0df58d8c827114621b1,
                0x379900185a203b6c5090000000000004ba59486b578ec719,
                0xa81227d10613040d7458910000000000000006a86b85c791,
                0x5ab442bcc4610c0ed8059dc101c0000000000000005bc436,
                0x9837c0db68dccfc1100b90025821c3021778d340cd046cb5,
                0x1500480007d4182800f90a58bb84732098b001c0001a2142,
                0x800830fda7b184136fd100002b861400763c85a65784f665,
                0x7820a000b7e48e9174fcca63c08a0002badeef7f2d288162]))
              (.leaf 757 (packHex 0 [
                0x2235c8,
                0x588b4c199af303600c00019523030003072ca3a2ab6d7256]))))
          (.node
            (.node
              (.leaf 758 (packHex 0 [
                0x200000,
                0x4662227270bde2ffa763b93f0da0edc08e93c9020,
                0xc2db239189c33cbd4000136202000d0d4e1b0e4bf50d64]))
              (.leaf 759 (packHex 0 [
                0x60000000000002bdad,
                0xf454ad4255250d3a3e10fc12000c455090a0000000000000,
                0xefbbad89ec0f5398506660b808d8026038e1006d0d9e82,
                0x49c065909200228003ae0c1000a375cf04e2106a56200002,
                0xd8406001b792e34a04a731ddc1060002de58c69c9e3a99ac])))
            (.node
              (.leaf 760 (packHex 0 [
                0x40000000000112160b8655876ed98e273,
                0x6f0f1ca2988316f1ca06000000000000000b0d15ca2af15e,
                0x9d5e4bba0b00838021a20e080020952d980fe1c4eff80005,
                0xb8404001261b37505518ab6b010400033ba1db9f23269796]))
              (.leaf 761 (packHex 0 [
                0x600000000000180144d15fd98ae5bfbcc,
                0xe2db15a1c2819db1ca0812047d72516e3730bb6401780030,
                0x606060020c3ff43e1a4df21b41060002134d048f85e53530])))))
        (.node
          (.node
            (.node
              (.leaf 762 (packHex 0 [
                0x5000000000011841b8,
                0xb55a15a045f78b81cb9212331445c9d0a080000000000000,
                0x10a5821fb2c1413df4289aa1100f7005fb9100c16fce7fb0,
                0x433f0c7c71802500041a0c08000e0d547c31ae63e4380001,
                0x6830400139c8893f6546b066c08500043b3c6e56e4c1c0c8]))
              (.leaf 763 (packHex 0 [
                0x200000,
                0x343b114af8dc7f0aa5a2897710012840cded49020,
                0x34b64faff6576be8c000174202000305c5845fc7f4ae84])))
            (.node
              (.leaf 764 (packHex 0 [
                0x1489e3c09,
                0xaf2fd9eeb624024019a0058b03820067e73cf8616d57781a]))
              (.leaf 765 (packHex 0 [
                0x90000000000000851fe9d828424859e23,
                0x2add0b60b7005c47890c00a2cb206fec4f1dac5c00cc0011,
                0xc850a0001e2d5f0c9d05ab8e810a0005155a8ea95331e3f8]))))
          (.node
            (.node
              (.leaf 766 (packHex 0 [
                0x800000000005ac323c0344e6,
                0xa74097922dbf90418e821761c501000b31bed79e7f73d0d8]))
              (.leaf 767 (packHex 0 [
                0x4000000000000aaf4,
                0xad56f0d3957928c117e11561b9418fa4ca077ba0c00f5a2e,
                0xb1d3998808c0608014260e080067eba8a6db68b88e700004,
                0x10404001e810a8dd1f913dd0408400035b5354bc4cf7242e])))
            (.node
              (.leaf 768 (packHex 0 [
                0x800000000000041e8,
                0xa561747e20abbeda62d910012640cb7e490ca2ecbc090e17,
                0xa0a4748070047800c250e140077ff8d1e85b255b8680002,
                0xe440a00396d3e43fddb7886040890020b9ab02de958c9a42]))
              (.leaf 769 0x1000222c409f7f09ecb2e))))))

/-- Kernel-checked Algorithm 1 certificate for `706 ≤ b ≤ 769`. -/
theorem certChunk_011_ok : ∃ node : CertNode, verifyNode node 706 769 = true :=
  ⟨certChunk_011, by decide⟩

private def certChunk_012 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 770 (packHex 0 [
                0x24000000000544f5d0080cb877272e7a23f7cc0f14,
                0x3219c3723f85880000000000004e9ce2550c3d38fac913f0,
                0x3712a16d012369090e0000000000000128708c34ac98300e,
                0xc35cce1140f78060411019ee942f24944604c4f7280f80a8,
                0x1fcb1c2804c801ee8dc0cd503c90039000540142800ac0,
                0x989f8e8ef4c82700006e881400babe5acca5aad221700000,
                0x9030a0015eba40b4c6a4514ac089001c53bc67a7a5549cca]))
              (.leaf 771 (packHex 0 [
                0x200000,
                0x3574e2f7385747e0961acf72b18220b4213248a020,
                0xf836c295f4386070c000256202000375e6f91298ea2bfa])))
            (.node
              (.leaf 772 (packHex 0 [
                0x201ad7,
                0xab16fa31654ae2a00d4001de230300037d8428f021f9b8a6]))
              (.leaf 773 (packHex 0 [
                0x605475,
                0xc8c95ba374f72f600be0018ea30900025ad434e233b9f20a]))))
          (.node
            (.node
              (.leaf 774 (packHex 0 [
                0x80000000000000,
                0x90980314f3fa464b94ff71e16c16e00b879920c0c1acb978,
                0x87d1a41bae00320006b48c08000334bdb5d6fd50d7400001,
                0xf04040007cafbf4b633cb14e80840008dadb494666d81f30]))
              (.leaf 775 (packHex 0 [
                0x237b9d2dd5a91f79b456a03c02740071847020,
                0x1fd35479dddec7f9dc0000441820005aef2d7146c5c32e6])))
            (.node
              (.leaf 776 (packHex 0 [
                0x2000000000,
                0x7ee8cec6eedf35b21e6c6ee3fc0e11c1c1428ddfe58700,
                0x232c05c6708ef1dbdbedff430f211080b2fe49,
                0xc000000000000001c2e6ae3141b56e226de9e0cc0a50030,
                0xff90143d8e0ab9455558c15b900320006b48c10009bd8462,
                0xaf7e730236800f0000ea8a100078c63b6241c2b8e4580001,
                0x3080003f80722b207cce3a4108000c8f91016fe48d1680]))
              (.leaf 777 (packHex 0 [
                0x700,
                0x39cf2791fabdfafd12f28103114148c0f4be09,
                0xc000000000000008728b2eabf77e1344193ca0e40c20040,
                0x109015155edeef367a952c9e180390008628c10003ebacb2,
                0xa5b168ecac00108001188a1000761f789c8cb5d6a9a80001,
                0x2430800205f640846994ab01810700047e23c215934470cc])))))
        (.node
          (.node
            (.node
              (.leaf 778 (packHex 0 [
                0x10000000000000012fdbb5ead,
                0xa696c9c6587283d034a01264e402000569ad55d1dd39f87a]))
              (.leaf 779 (packHex 0 [
                0x200000,
                0x5d303b8ab4c6dcdc89be304e039000d3b87020,
                0x1621249cd5bb23140c00005e1820004bc3bd2f22bfdebc2])))
            (.node
              (.leaf 780 (packHex 0 [
                0x700000000000f80a732614,
                0x53a6099b16875c68f2168a1c55ac50c000000000000040c2,
                0x6234e2cf6657c1710df0ba0be40626a89140000000000000,
                0x37984c51798db012cc43e09006400155d0e2001c75f93b,
                0x40ca90fc7f801a8002518a2000f64983b5f8406a6fd80002,
                0x41000519252aae11f67020410e00040089c2090e21fad6]))
              (.leaf 781 (packHex 0 [
                0x200000,
                0x30fda14811613393f28c53082072c02a6308020,
                0x11a26defabe7c2ff580000a8182000f51ae509473a01e5c]))))
          (.node
            (.node
              (.leaf 782 (packHex 0 [
                0xc000000000001608d65c9b3581d308945efc62a83,
                0x6b831502141400000000000000cd4358123c9850767f638c,
                0x1d81920087e32020415e170b3f1731ed42f005c000bb3181,
                0x800e5bcc7fe86646e9c3000080880c006a4ee4b68b4d057e,
                0xe8206001bda7ac81084a12a88086002797993b472f5d385e]))
              (.leaf 783 (packHex 0 [
                0x300000,
                0x20d7af03fe5b7e52b75718f2afc0e9341f74315d965,
                0x8b0000000000018614ac70ceddf25aeaa01ca715a1c2019c,
                0xf18a140000000000001209d52237646f2df87958b6184192,
                0xd7e492240000000000000031abd783391f0eda082d4c1b,
                0x1670070df2042f3af7a2d52d11606ecf01e0140003b0238,
                0x701421284ce1ca6022dca008e000f6c3060027976c14ec69,
                0x5da04c0040000408286006542fa6f77baebccb2000086103,
                0xc0b3dbe3fcbdec9f30000118618004913104f9d948e75,
                0x7820c001ef205e3a558849bac08c0014c3d6c61bc73266a2])))
            (.node
              (.leaf 784 0)
              (.leaf 785 (packHex 0 [
                0x300000000,
                0x1c931af5e2389426b2a34b94ea40e9341f7e31787c58a0,
                0x64b3606d787d7ac1717cdc50c20c9406c214,
                0x910c55a38c34bb64b3a0b54078050000ec58e18017227e4f,
                0x903de4a17d00100001020a1c027b1c7355abbbf05d380000,
                0x8c30c001f96b838b8427511d408c0014acb67d45503a5f68]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 786 (packHex 0 [
                0x6000000000003d5888,
                0xfa573482cd895ca27771541b6c18c2f4a0a0000000000000,
                0x57f7efb1ad58d604623d8e0ec0c980442c90102ca9e4077,
                0x4094a02900002e0005dd8c0c00ab4ed091fc6a1b4b780004,
                0x8406000862d704a60189ad6c1060002459f2375ba4e543a]))
              (.leaf 787 (packHex 0 [
                0x10005a,
                0xc52e5c8df3cf8ac004a00054628100027acfe54b0ea3676a])))
            (.node
              (.leaf 788 (packHex 0 [
                0x700000,
                0xf80e058dfe44413f9f9b2edf98f416ae1ca01250c0,
                0x81428b3dbce89bf58e0bdab0bc0bf4063418,
                0x9159bac4202679d50f1545c0900648015828e2000d7aa3c4,
                0x57569ad92801a8002548a2001e7ac64e682944ce8c80002,
                0x441000242f68ce09ab3311b810e0002b33e416951bbf238]))
              (.leaf 789 (packHex 0 [
                0x3124e3,
                0xdb85c0e5e6b8a0801020028e430400308edcbcadb28e2b3e]))))
          (.node
            (.node
              (.leaf 790 (packHex 0 [
                0x200000,
                0x697d3dda5c23cdecef4ff975b1e42cd43826e8a020,
                0x38da74abf2378d6e080003082020003fd22e2becbc838da]))
              (.leaf 791 (packHex 0 [
                0x700,
                0x4962724957cd1c5566a4cf5f11614c40f926c9,
                0xc000000000000009b50597a78c9c6d62cff860e80c38041,
                0x6901434cdc33106572e9e48e803980087c0c1000333a59a,
                0x90ddabd89801100011b0a100005db6f5457d71235780001,
                0x243080001092d71143fa9ce3010700036b045cdbd055059a])))
            (.node
              (.leaf 792 (packHex 0 [
                0x4000000,
                0xcc79d408e4270b154b108b1ca91f1c7c29da1450700,
                0x65cda418c7a9bd57b8606d150f4113c0b6af09,
                0xc0000000000000138f2b3f3c27b9201171e560d00a68031,
                0xd690146cce7245e7636a5018700328006cc0c100166828b4,
                0x852753967b800f0000ed0a1000ce6cd7d098c559ef780001,
                0x308007b55185aadc2fb850c1080008791324f0a7a0ef0a]))
              (.leaf 793 (packHex 0 [
                0x5000000000001fbb2a,
                0xd0ee9f02cb4db8f830b1962334258674a080000000000000,
                0x5187b86c8030d8d1a8e2220dc0b7003a31900c1b1b0c7aa,
                0x9c5ca8de42801d8002d18a0c0220f15ae562a82471580001,
                0x14306002e51ab2720a54b58e0085000250b3165b9643fc54])))))
        (.node
          (.node
            (.node
              (.leaf 794 (packHex 0 [
                0x400000,
                0x12031a0598e1c327c75cae54714e1ac817cd94a040,
                0x376bd5246c64cc880001fa2040002e421a1e28a8f9612]))
              (.leaf 795 (packHex 0 [
                0x50000000000245b499,
                0x87cd2426bb39a0576922235144a68a8a080000000000000,
                0x8d7a4a725e929654deada61180fe80649e900c0a0c0dd62,
                0x17ae6ecaf580260004400c0c061da6ef62b5422c9cd00001,
                0x6c304000fe0d916c41023c2880850003747fc65683a82492])))
            (.node
              (.leaf 796 (packHex 0 [
                0x800000000011f7ed60ccbbf9e51,
                0x6738d4ddc0f138201a33144e5820019b78e13ba2c9b4198]))
              (.leaf 797 (packHex 0 [
                0x3000000000000000674d32b6d,
                0xaa354669433f830026400acca388000272094322f0c0d016]))))
          (.node
            (.node
              (.leaf 798 (packHex 0 [
                0x8000000000000861e326180f14c0aad02a2,
                0x3130176412fcf490e00000000000000be30f777e6cbb942,
                0x8b83ae1180fd0063c1101a0a7d0eaa318d602092e81000ab,
                0x20c01c280678f890bc2aaeb7b9700390005601428044ae,
                0x506f225a95b2b9000070881404540043ec47643518200000,
                0x9430a002c0522ec2489cfd57c088000239f9bf88d5db74d4]))
              (.leaf 799 (packHex 0 [
                0x380000000000c9ca8e2cee,
                0xebb27aeee0dfb3d9071930221832506000000000000064fb,
                0x10b19c7e5b968d2ebdb0c80d1407344090a0000000000000,
                0x491be4bd6e300d5f456c209806c80185b0e100215a870a,
                0x6291795a2a801c0002928a10007b4b67fd557fa063b80002,
                0x2c40800308545799745fe9b901070002c4d1cc13a7b19094])))
            (.node
              (.leaf 800 (packHex 0 [
                0x100000000000004,
                0x21fc403f1171768e6bb1cf620825d81aad61218e21d22ffe,
                0x47119843010049000c908c14005bbfc4e4d3a5e9ee500002,
                0xf440a0056a7c2a85a3c5e85fc08900062a4da4e856caa872]))
              (.leaf 801 (packHex 0 [
                0x1002dd,
                0x9104aae04b7d1360080000cd02810005c597f0735b4f786e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 802 (packHex 0 [
                0x200000,
                0x68854118f00f931d47cf2db0c60ce8070d049020,
                0x32d3d88f107ba9f7c00011220200027adc604db902f20a]))
              (.leaf 803 (packHex 0 [
                0x80000000000000,
                0x14f1dde013221f0d22e276a1241108070c2100c0bfad6fd5,
                0x1866e73cfe80280004a10c080269e95579b91f2367580001,
                0x8430400079eac392f0fbbc86008400026c1dee57e1d87f36])))
            (.node
              (.leaf 804 (packHex 0 [
                0x30000000000001998eefdd8cea35f295c,
                0x924d0ea10340a4f589040277b5984b8f2dc018c80104001a,
                0x20502003a044034bfa919ff541030002c1821ed62a565414]))
              (.leaf 805 (packHex 0 [
                0x600000,
                0xb35d899f49237074f45af69113c18d014f33c9060,
                0x1eb0d5869dbe4b16840001da2060002fb5e414ad65c396c]))))
          (.node
            (.node
              (.leaf 806 (packHex 0 [
                0x26d9b1f341b531b408bba04002bc0088b07020,
                0x4e8f109e9cd39c172000004a1820005d2d573720d564a02]))
              (.leaf 807 (packHex 0 [
                0x200000,
                0x105c6ee1c3279df36fa1ff078066c0235148020,
                0x1bdaa5837ab564ba240000981820003005a83459c163956])))
            (.node
              (.leaf 808 (packHex 0 [
                0x400000,
                0x28d7d7833d73f6c52d16305a045c0128b87060,
                0x2db9254f2714dc37d000006e18500021035af5c12206864]))
              (.leaf 809 0x1007396d656060446217e))))
        (.node
          (.node
            (.node
              (.leaf 810 (packHex 0 [
                0x4000000000002a7509504f5996047f157,
                0xb8f313c18b014c8bc906000000000000000218571b2e0ce9,
                0x22a188120840590011838e08000395191579233fae100003,
                0xb0404000808f648ef334ec4bc084000397615c076b8d666a]))
              (.leaf 811 (packHex 0 [
                0x80000000000011001b82f038,
                0x51d23f54ca5f88509c0070330481000c6e728d2c5973c486])))
            (.node
              (.leaf 812 (packHex 0 [
                0x50000000000162a613,
                0x6f0ede58affbdb36a9590c19f823e0d85090000000000003,
                0xa7a4cf0558730cb80dbb2bb11014240ecc98910000000000,
                0x130dc8f4b53aceae1f855661140fa0061ab901de0763,
                0xb9338874620aee01180c10028491c302bc369cb0fac2a250,
                0x26004b00084f182805a7f3699a1b5ad00bc001d0001b6142,
                0x8003e372c6d1b66d27a800002d061400b11f92c0d7eaace3,
                0x1820a0002806e910755a6496c08a000b1ae6d6250cc130dc]))
              (.leaf 813 (packHex 0 [
                0x50000000000001dedf,
                0x8da9aa6e94db42293730f411500b82289080000000000000,
                0x3cc47cf12d162385542ae0940678016960e0c0026bda85,
                0xb670036b6f80130001628a0c00c8e39dab53dd6410480000,
                0xac3060012213600662cb2238c085000c9c0a36cbe53a8dde]))))
          (.node
            (.node
              (.leaf 814 (packHex 0 [
                0x102a19,
                0xbeea593e464b18600c4001a003010003e20304fe1cae67be]))
              (.leaf 815 (packHex 0 [
                0x300000000000000a3a2e4e22d8d59fd81,
                0x767d08c07ec0320d48040013cfce83c469ffe54c00a0000b,
                0xc8504000538b0c5abc240fb1410300336a6a0e580659ebfa])))
            (.node
              (.leaf 816 (packHex 0 [
                0x50000000000072168c,
                0x6fb04b084561be915b11bc27f02e5280a080000000000000,
                0x731067f0297170fa502eee0ec0ca8044ce900c059cdab1d,
                0xb1945001800200003318a08002141259dd73b5f0ca00001,
                0x2c306007fe640ed8b04917c9c08500270ae41bb7f4308f16]))
              (.leaf 817 (packHex 0 [
                0x380000,
                0x2dcc0e371341d9312b8553ff78d412ae14b6745060,
                0xe38636af03980ee5b842df0a60a1c04b270,
                0x80b17c141bacfa742e404d808005780110a8e1000e5dc056,
                0x3731e6e2b80178001ee8a10001def34fc649d0606f80001,
                0xc0308001056277179398694381070002c86fa2de1c2331ea]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 818 (packHex 0 [
                0x800000000000a892196f2b12477968da9,
                0x462b18c2204236efca0c0000000000000009749d678c1c5b,
                0x6c9ea609c071001a1e8e100038d7e5e804067ac2d80004,
                0xd0408000acc532797a2ad1e3c08800038ce57ffa53ab04de]))
              (.leaf 819 (packHex 0 [
                0x50,
                0x6bc13ae51baaa9ab9be85cf0c20c9006bf08,
                0x908e09622fa6461c2edbf0c078050000eba8e0c00fabb4bd,
                0x6e51e89ed000100001010a0c001684c17bf71a8ab3900000,
                0x8c30600066e808dd35cd31c000850006a379dacbfde83cb2])))
            (.node
              (.leaf 820 (packHex 0 [
                0x40000000000031e74e3b0efb938b4a8e2,
                0xd7b91862130220764a06000000000000000be20f9ae3375d,
                0xc13808ea09806f0019560e08004ae99627891ab174100004,
                0xb4404000fdc8c67a24bab748c08400117dfdd46ad51e952e]))
              (.leaf 821 0x40002ff4923cc8e30a572)))
          (.node
            (.node
              (.leaf 822 (packHex 0 [
                0x80000000000000,
                0xca9f985555bb3c97fd7d6e1281150073e0900c0ad873503,
                0xef2293348480288004b80c08003a18bab69f96470ea80001,
                0x88304000afb700166d49c11c808400032f5739cafbf2515a]))
              (.leaf 823 0x2e4cdf3f46881dba2))
            (.node
              (.leaf 824 (packHex 0 [
                0x400000000000c5aab7689d567dbd60e5e,
                0xe9a51ec2de43a6278a06000000000000001759440776bee2,
                0x65eee6460b808d8025f98e08002e400a8bec711d13b00006,
                0x2c4040002cbf9a046f7a8abfc10400027c1f50dea270f8c2]))
              (.leaf 825 (packHex 0 [
                0x4000000000009374280a19702f45aa834,
                0xcc8b1b627042c8880a060000000000000036e6e1b093da66,
                0x3c1f9160a807d801efe8e0800041acb8dfa166819b80005,
                0x64404001eb7771f13535f8a1c104000d7dfd3ec9fa65d01e])))))
        (.node
          (.node
            (.node
              (.leaf 826 (packHex 0 [
                0x10020c,
                0x7aa8181d55e2ea006c0009ba281000643e49b5724632c70]))
              (.leaf 827 (packHex 0 [
                0x30000000000007e5332fb886c4c0f94f6,
                0x4385128169c11f10c9040931d7edf5f0f26c326801440025,
                0xbc602000733aaef259315d76c103001d18f059bdded1228a])))
            (.node
              (.leaf 828 (packHex 0 [
                0xc00000000003bd861177ccd337df432fa18b63ac5,
                0x660698c69414000000000000025cf43cfb6df8781434a664,
                0x26824b00ffcc2020749a539e210456d2f8c007c00135f181,
                0x8016c18a5a8d622506570000bb880c0037596aca915528af,
                0x90206001fea7bc08c8c07cb600860002496429ab1a1e754a]))
              (.leaf 829 (packHex 0 [
                0x10000000000000001467ac586,
                0x6cd58e205ea082a01fa007db638200020cd80a944bb15b5a]))))
          (.node
            (.node
              (.leaf 830 (packHex 0 [
                0x3000000000000005f375f3b589314bbd7,
                0x8779088079802ea3c8040086ad6ab7c845e19a4c009c000b,
                0x3c5040002c976f60da99ed02c103000446e16e290846e236]))
              (.leaf 831 (packHex 0 [
                0x2e25ea5923d575403004004a034800b9387020,
                0xb5006903014b1e55c000056182000594b442e0961d1184])))
            (.node
              (.leaf 832 (packHex 0 [
                0x600000000000134a219bb85b47cfeb04b,
                0xaaab12015b410c3e890800d749f74c4bf2e27f7401380024,
                0x10606000905c29459fa78306c1060008af85c4ea3ecc7a56]))
              (.leaf 833 (packHex 0 [
                0x2c7a7920e8e8cd60e7eba04a033c00b5147020,
                0x6082ea73f423af140000056182000223f5b13a4343b802])))))))

/-- Kernel-checked Algorithm 1 certificate for `770 ≤ b ≤ 833`. -/
theorem certChunk_012_ok : ∃ node : CertNode, verifyNode node 770 833 = true :=
  ⟨certChunk_012, by decide⟩

end Papers.arxiv_2406_06191
