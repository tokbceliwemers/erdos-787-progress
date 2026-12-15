import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.abspath(__file__))

PURE_LEAN_MODULES = [
    "Erdos787Standalone.lean",
    "ThresholdsStandalone.lean",
    "Threshold45Standalone.lean",
    "WitnessesStandalone.lean",
    "NewWitnessesStandalone.lean",
    "InfiniteFamilyStandalone.lean",
    "GeometryAndCarriesStandalone.lean",
    "AsymptoticClosureStandalone.lean",
    "MixedRadixParityCounterexampleStandalone.lean",
    "RelationCalibrationStandalone.lean",
    "ConditionedLowerBoundArithmetic.lean",
]

MATHLIB_LEAN_MODULES = {
    "analytic/Erdos787Analytic/GraphCount.lean": "Erdos787Analytic.GraphCount",
    "analytic/Erdos787Analytic/ConditionedGraphPair.lean": "Erdos787Analytic.ConditionedGraphPair",
    "analytic/Erdos787Analytic/ConditionedGraphBudget.lean": "Erdos787Analytic.ConditionedGraphBudget",
    "analytic/Erdos787Analytic/OneThirteenthScale.lean": "Erdos787Analytic.OneThirteenthScale",
    "analytic/Erdos787Analytic/RelativeSamplerCore.lean": "Erdos787Analytic.RelativeSamplerCore",
    "analytic/Erdos787Analytic/DensityGainLedger.lean": "Erdos787Analytic.DensityGainLedger",
    "analytic/Erdos787Analytic/ConfigurationExtraction.lean": "Erdos787Analytic.ConfigurationExtraction",
    "analytic/Erdos787Analytic/ConfigurationCount.lean": "Erdos787Analytic.ConfigurationCount",
    "analytic/Erdos787Analytic/SamplerTailInterface.lean": "Erdos787Analytic.SamplerTailInterface",
    "analytic/Erdos787Analytic/ChernoffStep.lean": "Erdos787Analytic.ChernoffStep",
    "analytic/Erdos787Analytic/HoeffdingBernoulli.lean": "Erdos787Analytic.HoeffdingBernoulli",
    "analytic/Erdos787Analytic/BoundedMGF.lean": "Erdos787Analytic.BoundedMGF",
    "analytic/Erdos787Analytic/SubGaussianProduct.lean": "Erdos787Analytic.SubGaussianProduct",
    "analytic/Erdos787Analytic/SubGaussianMFold.lean": "Erdos787Analytic.SubGaussianMFold",
    "analytic/Erdos787Analytic/SubGaussianTailOn.lean": "Erdos787Analytic.SubGaussianTailOn",
    "analytic/Erdos787Analytic/SamplerBernsteinTail.lean": "Erdos787Analytic.SamplerBernsteinTail",
    "analytic/Erdos787Analytic/SamplerEmpiricalBernstein.lean": "Erdos787Analytic.SamplerEmpiricalBernstein",
    "analytic/Erdos787Analytic/SamplerTupleCounting.lean": "Erdos787Analytic.SamplerTupleCounting",
    "analytic/Erdos787Analytic/SamplerMomentBound.lean": "Erdos787Analytic.SamplerMomentBound",
    "analytic/Erdos787Analytic/SamplerAverage.lean": "Erdos787Analytic.SamplerAverage",
    "analytic/Erdos787Analytic/SamplerAssembly.lean": "Erdos787Analytic.SamplerAssembly",
    "analytic/Erdos787Analytic/TuranConflict.lean": "Erdos787Analytic.TuranConflict",
    "analytic/Erdos787Analytic/MidpointCount.lean": "Erdos787Analytic.MidpointCount",
    "analytic/Erdos787Analytic/Sub148DyadicChain.lean": "Erdos787Analytic.Sub148DyadicChain",
    "analytic/Erdos787Analytic/Sub154FreshGamma.lean": "Erdos787Analytic.Sub154FreshGamma",
    "analytic/Erdos787Analytic/Sub156HlogpGap.lean": "Erdos787Analytic.Sub156HlogpGap",
    "analytic/Erdos787Analytic/Sub160AlignedIteration.lean": "Erdos787Analytic.Sub160AlignedIteration",
    "analytic/Erdos787Analytic/Sub162FuelBound.lean": "Erdos787Analytic.Sub162FuelBound",
    "analytic/Erdos787Analytic/Sub168Iteration162.lean": "Erdos787Analytic.Sub168Iteration162",
    "analytic/Erdos787Analytic/Sub166AssemblyScale.lean": "Erdos787Analytic.Sub166AssemblyScale",
    "analytic/Erdos787Analytic/Sub171Hp1Int.lean": "Erdos787Analytic.Sub171Hp1Int",
    "analytic/Erdos787Analytic/Sub179Mid167.lean": "Erdos787Analytic.Sub179Mid167",
    "analytic/Erdos787Analytic/Sub181HtHrep.lean": "Erdos787Analytic.Sub181HtHrep",
    "analytic/Erdos787Analytic/Sub180KhypAvg.lean": "Erdos787Analytic.Sub180KhypAvg",
    "analytic/Erdos787Analytic/Sub183HmcardHunif.lean": "Erdos787Analytic.Sub183HmcardHunif",
    "analytic/Erdos787Analytic/Sub190InitMid.lean": "Erdos787Analytic.Sub190InitMid",
    "analytic/Erdos787Analytic/Sub187Extract.lean": "Erdos787Analytic.Sub187Extract",
    "analytic/Erdos787Analytic/Sub192WeakDenom.lean": "Erdos787Analytic.Sub192WeakDenom",
    "analytic/Erdos787Analytic/Sub188Scaled.lean": "Erdos787Analytic.Sub188Scaled",
    "analytic/Erdos787Analytic/Sub184StageProd.lean": "Erdos787Analytic.Sub184StageProd",
    "analytic/Erdos787Analytic/Sub186Alt1Init.lean": "Erdos787Analytic.Sub186Alt1Init",
    "analytic/Erdos787Analytic/Sub193FloorLen.lean": "Erdos787Analytic.Sub193FloorLen",
    "analytic/Erdos787Analytic/Sub185AvgPerIndex.lean": "Erdos787Analytic.Sub185AvgPerIndex",
    "analytic/Erdos787Analytic/Sub195Compose.lean": "Erdos787Analytic.Sub195Compose",
    "analytic/Erdos787Analytic/Sub194HrepP1prod.lean": "Erdos787Analytic.Sub194HrepP1prod",
    "analytic/Erdos787Analytic/Sub199Audit184.lean": "Erdos787Analytic.Sub199Audit184",
    "analytic/Erdos787Analytic/Sub200Close.lean": "Erdos787Analytic.Sub200Close",
    "analytic/Erdos787Analytic/Sub201FinalG.lean": "Erdos787Analytic.Sub201FinalG",
    "analytic/Erdos787Analytic/Sub196InitCases.lean": "Erdos787Analytic.Sub196InitCases",
    "analytic/Erdos787Analytic/Sub198BonferroniSigma.lean": "Erdos787Analytic.Sub198BonferroniSigma",
    "analytic/Erdos787Analytic/Sub203HostPrefix.lean": "Erdos787Analytic.Sub203HostPrefix",
    "analytic/Erdos787Analytic/Sub205Gdef.lean": "Erdos787Analytic.Sub205Gdef",
    "analytic/Erdos787Analytic/Sub206RationalProj.lean": "Erdos787Analytic.Sub206RationalProj",
    "analytic/Erdos787Analytic/Sub204HostContra.lean": "Erdos787Analytic.Sub204HostContra",
    "analytic/Erdos787Analytic/Sub208NearAmbient.lean": "Erdos787Analytic.Sub208NearAmbient",
    "analytic/Erdos787Analytic/Sub210HrepProd.lean": "Erdos787Analytic.Sub210HrepProd",
    "analytic/Erdos787Analytic/Sub209Hp1Prod.lean": "Erdos787Analytic.Sub209Hp1Prod",
    "analytic/Erdos787Analytic/Sub211Hp1Subsets.lean": "Erdos787Analytic.Sub211Hp1Subsets",
    "analytic/Erdos787Analytic/Sub212HrepDown.lean": "Erdos787Analytic.Sub212HrepDown",
    "analytic/Erdos787Analytic/Sub213AvgRep.lean": "Erdos787Analytic.Sub213AvgRep",
    "analytic/Erdos787Analytic/Sub214OffDiag.lean": "Erdos787Analytic.Sub214OffDiag",
    "analytic/Erdos787Analytic/Sub215FourierPair.lean": "Erdos787Analytic.Sub215FourierPair",
    "analytic/Erdos787Analytic/Sub216L2Pair.lean": "Erdos787Analytic.Sub216L2Pair",
    "analytic/Erdos787Analytic/Sub217TailGain.lean": "Erdos787Analytic.Sub217TailGain",
    "analytic/Erdos787Analytic/Sub218SignedMain.lean": "Erdos787Analytic.Sub218SignedMain",
    "analytic/Erdos787Analytic/Sub219ModelSq.lean": "Erdos787Analytic.Sub219ModelSq",
    "analytic/Erdos787Analytic/Sub220TripleTau.lean": "Erdos787Analytic.Sub220TripleTau",
    "analytic/Erdos787Analytic/Sub222TripleTau219.lean": "Erdos787Analytic.Sub222TripleTau219",
    "analytic/Erdos787Analytic/Sub221PerFibre.lean": "Erdos787Analytic.Sub221PerFibre",
    "analytic/Erdos787Analytic/Sub223AvgPairEighth.lean": "Erdos787Analytic.Sub223AvgPairEighth",
    "analytic/Erdos787Analytic/Sub224CloseAvg.lean": "Erdos787Analytic.Sub224CloseAvg",
    "analytic/Erdos787Analytic/Sub225Q1Clique.lean": "Erdos787Analytic.Sub225Q1Clique",
    "analytic/Erdos787Analytic/Sub226CosetClique.lean": "Erdos787Analytic.Sub226CosetClique",
    "analytic/Erdos787Analytic/Sub227ProducedScale.lean": "Erdos787Analytic.Sub227ProducedScale",
    "analytic/Erdos787Analytic/Sub228CosetIneq.lean": "Erdos787Analytic.Sub228CosetIneq",
    "analytic/Erdos787Analytic/Sub229KMExtract.lean": "Erdos787Analytic.Sub229KMExtract",
    "analytic/Erdos787Analytic/Sub230KMHp1.lean": "Erdos787Analytic.Sub230KMHp1",
    "analytic/Erdos787Analytic/Sub231WeakFibre.lean": "Erdos787Analytic.Sub231WeakFibre",
    "analytic/Erdos787Analytic/Sub232TernaryExcl.lean": "Erdos787Analytic.Sub232TernaryExcl",
    "analytic/Erdos787Analytic/Sub233Assembly.lean": "Erdos787Analytic.Sub233Assembly",
    "analytic/Erdos787Analytic/Sub234CliqueSq.lean": "Erdos787Analytic.Sub234CliqueSq",
    "analytic/Erdos787Analytic/Sub235CliqueKM.lean": "Erdos787Analytic.Sub235CliqueKM",
    "analytic/Erdos787Analytic/Sub237HFNum.lean": "Erdos787Analytic.Sub237HFNum",
    "analytic/Erdos787Analytic/Sub238HF235.lean": "Erdos787Analytic.Sub238HF235",
    "analytic/Erdos787Analytic/Sub239CumRatio.lean": "Erdos787Analytic.Sub239CumRatio",
    "analytic/Erdos787Analytic/Sub241KMFormal.lean": "Erdos787Analytic.Sub241KMFormal",
    "analytic/Erdos787Analytic/Sub240RatioStep.lean": "Erdos787Analytic.Sub240RatioStep",
    "analytic/Erdos787Analytic/Sub241bRatioKM.lean": "Erdos787Analytic.Sub241bRatioKM",
    "analytic/Erdos787Analytic/Sub242InitFirst.lean": "Erdos787Analytic.Sub242InitFirst",
    "analytic/Erdos787Analytic/Sub244KMAudit.lean": "Erdos787Analytic.Sub244KMAudit",
    "analytic/Erdos787Analytic/Sub243TraceAlt.lean": "Erdos787Analytic.Sub243TraceAlt",
    "analytic/Erdos787Analytic/Sub241cPairstep.lean": "Erdos787Analytic.Sub241cPairstep",
    "analytic/Erdos787Analytic/Sub245Dense.lean": "Erdos787Analytic.Sub245Dense",
    "analytic/Erdos787Analytic/Sub248AssemblyTA.lean": "Erdos787Analytic.Sub248AssemblyTA",
    "analytic/Erdos787Analytic/Sub246DenseWeak.lean": "Erdos787Analytic.Sub246DenseWeak",
    "analytic/Erdos787Analytic/Sub247Pairstep.lean": "Erdos787Analytic.Sub247Pairstep",
    "analytic/Erdos787Analytic/Sub249ReachDense.lean": "Erdos787Analytic.Sub249ReachDense",
    "analytic/Erdos787Analytic/Sub250GapFibre.lean": "Erdos787Analytic.Sub250GapFibre",
    "analytic/Erdos787Analytic/Sub251SummedEquid.lean": "Erdos787Analytic.Sub251SummedEquid",
    "analytic/Erdos787Analytic/Sub252MainTerm.lean": "Erdos787Analytic.Sub252MainTerm",
    "analytic/Erdos787Analytic/Sub253UniformHno.lean": "Erdos787Analytic.Sub253UniformHno",
    "analytic/Erdos787Analytic/Sub254SummedIntMid.lean": "Erdos787Analytic.Sub254SummedIntMid",
    "analytic/Erdos787Analytic/Sub255FibreUniform.lean": "Erdos787Analytic.Sub255FibreUniform",
    "analytic/Erdos787Analytic/Sub256GreedyStep.lean": "Erdos787Analytic.Sub256GreedyStep",
    "analytic/Erdos787Analytic/Sub257FibreBudget.lean": "Erdos787Analytic.Sub257FibreBudget",
    "analytic/Erdos787Analytic/Sub258KmBlock.lean": "Erdos787Analytic.Sub258KmBlock",
    "analytic/Erdos787Analytic/Sub259PerFibreIter162.lean": "Erdos787Analytic.Sub259PerFibreIter162",
    "analytic/Erdos787Analytic/Sub260CarryLP.lean": "Erdos787Analytic.Sub260CarryLP",
    "analytic/Erdos787Analytic/Sub261GapFibreFix.lean": "Erdos787Analytic.Sub261GapFibreFix",
    "analytic/Erdos787Analytic/Sub262AssemblyB.lean": "Erdos787Analytic.Sub262AssemblyB",
    "analytic/Erdos787Analytic/Sub263SignedMain.lean": "Erdos787Analytic.Sub263SignedMain",
    "analytic/Erdos787Analytic/Sub264MainTermBudget.lean": "Erdos787Analytic.Sub264MainTermBudget",
    "analytic/Erdos787Analytic/Sub265YTransferBlocks.lean": "Erdos787Analytic.Sub265YTransferBlocks",
    "analytic/Erdos787Analytic/Sub266KmSpectral.lean": "Erdos787Analytic.Sub266KmSpectral",
    "analytic/Erdos787Analytic/Sub267YTransferEnergy.lean": "Erdos787Analytic.Sub267YTransferEnergy",
    "analytic/Erdos787Analytic/Sub268UniformParity.lean": "Erdos787Analytic.Sub268UniformParity",
    "analytic/Erdos787Analytic/Sub269ResidualModel.lean": "Erdos787Analytic.Sub269ResidualModel",
    "analytic/Erdos787Analytic/Sub270Km44.lean": "Erdos787Analytic.Sub270Km44",
    "analytic/Erdos787Analytic/Sub271SignedMainRec.lean": "Erdos787Analytic.Sub271SignedMainRec",
    "analytic/Erdos787Analytic/Sub272SandersAudit.lean": "Erdos787Analytic.Sub272SandersAudit",
    "analytic/Erdos787Analytic/Sub273Retention.lean": "Erdos787Analytic.Sub273Retention",
    "analytic/Erdos787Analytic/Sub274BogolyubovGap.lean": "Erdos787Analytic.Sub274BogolyubovGap",
    "analytic/Erdos787Analytic/Sub275InitMaxEquid.lean": "Erdos787Analytic.Sub275InitMaxEquid",
    "analytic/Erdos787Analytic/Sub276Km5.lean": "Erdos787Analytic.Sub276Km5",
    "analytic/Erdos787Analytic/Sub277FibreEquid.lean": "Erdos787Analytic.Sub277FibreEquid",
    "analytic/Erdos787Analytic/Sub278Km45.lean": "Erdos787Analytic.Sub278Km45",
    "analytic/Erdos787Analytic/Sub279Km54.lean": "Erdos787Analytic.Sub279Km54",
    "analytic/Erdos787Analytic/Sub280Km47.lean": "Erdos787Analytic.Sub280Km47",
    "analytic/Erdos787Analytic/Sub281Km6.lean": "Erdos787Analytic.Sub281Km6",
    "analytic/Erdos787Analytic/Sub282Km58.lean": "Erdos787Analytic.Sub282Km58",
    "analytic/Erdos787Analytic/Sub283Z0Max.lean": "Erdos787Analytic.Sub283Z0Max",
    "analytic/Erdos787Analytic/Sub284Km411.lean": "Erdos787Analytic.Sub284Km411",
    "analytic/Erdos787Analytic/Sub285Km7.lean": "Erdos787Analytic.Sub285Km7",
    "analytic/Erdos787Analytic/Sub286BogSharp.lean": "Erdos787Analytic.Sub286BogSharp",
    "analytic/Erdos787Analytic/Sub287Km85.lean": "Erdos787Analytic.Sub287Km85",
    "analytic/Erdos787Analytic/Sub288Km8.lean": "Erdos787Analytic.Sub288Km8",
    "analytic/Erdos787Analytic/Sub289Km77.lean": "Erdos787Analytic.Sub289Km77",
    "analytic/Erdos787Analytic/Sub290Km710.lean": "Erdos787Analytic.Sub290Km710",
    "analytic/Erdos787Analytic/Sub291Km89Stage.lean": "Erdos787Analytic.Sub291Km89Stage",
    "analytic/Erdos787Analytic/Sub292Km85Dyadic.lean": "Erdos787Analytic.Sub292Km85Dyadic",
    "analytic/Erdos787Analytic/Sub293SandersIter.lean": "Erdos787Analytic.Sub293SandersIter",
    "analytic/Erdos787Analytic/Sub294Km810.lean": "Erdos787Analytic.Sub294Km810",
    "analytic/Erdos787Analytic/Sub295Km89Avg.lean": "Erdos787Analytic.Sub295Km89Avg",
    "analytic/Erdos787Analytic/Sub296SandersRel.lean": "Erdos787Analytic.Sub296SandersRel",
    "analytic/Erdos787Analytic/Sub297OneStep.lean": "Erdos787Analytic.Sub297OneStep",
    "analytic/Erdos787Analytic/Sub298CrootSisask.lean": "Erdos787Analytic.Sub298CrootSisask",
    "analytic/Erdos787Analytic/Sub299Ss51.lean": "Erdos787Analytic.Sub299Ss51",
    "analytic/Erdos787Analytic/Sub300RelTransfer.lean": "Erdos787Analytic.Sub300RelTransfer",
    "analytic/Erdos787Analytic/Sub301Ex73.lean": "Erdos787Analytic.Sub301Ex73",
    "analytic/Erdos787Analytic/Sub302KmAssembly.lean": "Erdos787Analytic.Sub302KmAssembly",
    "analytic/Erdos787Analytic/Sub303SuccMin.lean": "Erdos787Analytic.Sub303SuccMin",
    "analytic/Erdos787Analytic/Sub304Ex73Exact.lean": "Erdos787Analytic.Sub304Ex73Exact",
    "analytic/Erdos787Analytic/Sub305L2Sampling.lean": "Erdos787Analytic.Sub305L2Sampling",
    "analytic/Erdos787Analytic/Sub306FibreLemma.lean": "Erdos787Analytic.Sub306FibreLemma",
    "analytic/Erdos787Analytic/Sub307Prop810.lean": "Erdos787Analytic.Sub307Prop810",
    "analytic/Erdos787Analytic/Sub308Mink2.lean": "Erdos787Analytic.Sub308Mink2",
    "analytic/Erdos787Analytic/Sub309PrimeSupply.lean": "Erdos787Analytic.Sub309PrimeSupply",
    "analytic/Erdos787Analytic/Sub310FibreLemma2.lean": "Erdos787Analytic.Sub310FibreLemma2",
    "analytic/Erdos787Analytic/Sub311SsP.lean": "Erdos787Analytic.Sub311SsP",
    "analytic/Erdos787Analytic/Sub312Bridges.lean": "Erdos787Analytic.Sub312Bridges",
    "analytic/Erdos787Analytic/Sub313B2.lean": "Erdos787Analytic.Sub313B2",
    "analytic/Erdos787Analytic/Sub314Iiiv.lean": "Erdos787Analytic.Sub314Iiiv",
    "analytic/Erdos787Analytic/Sub315SmoothAlign.lean": "Erdos787Analytic.Sub315SmoothAlign",
    "analytic/Erdos787Analytic/Sub316B3.lean": "Erdos787Analytic.Sub316B3",
    "analytic/Erdos787Analytic/Sub317Sampling.lean": "Erdos787Analytic.Sub317Sampling",
    "analytic/Erdos787Analytic/Sub318Ss51Forall.lean": "Erdos787Analytic.Sub318Ss51Forall",
    "analytic/Erdos787Analytic/Sub319SuccMinC.lean": "Erdos787Analytic.Sub319SuccMinC",
    "analytic/Erdos787Analytic/Sub320M1a.lean": "Erdos787Analytic.Sub320M1a",
    "analytic/Erdos787Analytic/Sub321M45.lean": "Erdos787Analytic.Sub321M45",
    "analytic/Erdos787Analytic/Sub322KmRecord2.lean": "Erdos787Analytic.Sub322KmRecord2",
    "analytic/Erdos787Analytic/Sub323H77Weak.lean": "Erdos787Analytic.Sub323H77Weak",
    "analytic/Erdos787Analytic/Sub324PrimeSmall.lean": "Erdos787Analytic.Sub324PrimeSmall",
    "analytic/Erdos787Analytic/Sub325Iiiv2.lean": "Erdos787Analytic.Sub325Iiiv2",
    "analytic/Erdos787Analytic/Sub326DblEta.lean": "Erdos787Analytic.Sub326DblEta",
    "analytic/Erdos787Analytic/Sub327Rank1.lean": "Erdos787Analytic.Sub327Rank1",
    "analytic/Erdos787Analytic/Sub328Prop810Exp.lean": "Erdos787Analytic.Sub328Prop810Exp",
    "analytic/Erdos787Analytic/Sub329Rank1Fix.lean": "Erdos787Analytic.Sub329Rank1Fix",
    "analytic/Erdos787Analytic/Sub330M1aResid.lean": "Erdos787Analytic.Sub330M1aResid",
    "analytic/Erdos787Analytic/Sub331Prop810V3.lean": "Erdos787Analytic.Sub331Prop810V3",
    "analytic/Erdos787Analytic/Sub332Iiiw.lean": "Erdos787Analytic.Sub332Iiiw",
    "analytic/Erdos787Analytic/Sub333Rank1Succ.lean": "Erdos787Analytic.Sub333Rank1Succ",
    "analytic/Erdos787Analytic/Sub334IiivFix.lean": "Erdos787Analytic.Sub334IiivFix",
    "analytic/Erdos787Analytic/Sub335Exponent.lean": "Erdos787Analytic.Sub335Exponent",
    "analytic/Erdos787Analytic/Sub336Capstone.lean": "Erdos787Analytic.Sub336Capstone",
    "analytic/Erdos787Analytic/Sub337PrimeEff.lean": "Erdos787Analytic.Sub337PrimeEff",
    "analytic/Erdos787Analytic/Sub338PrimeStrong.lean": "Erdos787Analytic.Sub338PrimeStrong",
    "analytic/Erdos787Analytic/Sub339H77Field.lean": "Erdos787Analytic.Sub339H77Field",
    "analytic/Erdos787Analytic/Sub340Rank1High.lean": "Erdos787Analytic.Sub340Rank1High",
    "analytic/Erdos787Analytic/Sub341D12.lean": "Erdos787Analytic.Sub341D12",
    "analytic/Erdos787Analytic/Sub342Capstone2.lean": "Erdos787Analytic.Sub342Capstone2",
    "analytic/Erdos787Analytic/Sub343D12Uncond.lean": "Erdos787Analytic.Sub343D12Uncond",
    "analytic/Erdos787Analytic/Sub344EtaFit.lean": "Erdos787Analytic.Sub344EtaFit",
    "analytic/Erdos787Analytic/Sub345Rank1Realize.lean": "Erdos787Analytic.Sub345Rank1Realize",
    "analytic/Erdos787Analytic/Sub346Width.lean": "Erdos787Analytic.Sub346Width",
    "analytic/Erdos787Analytic/Sub347Red810.lean": "Erdos787Analytic.Sub347Red810",
    "analytic/Erdos787Analytic/Sub348Red273.lean": "Erdos787Analytic.Sub348Red273",
    "analytic/Erdos787Analytic/Sub349Ex73Adj.lean": "Erdos787Analytic.Sub349Ex73Adj",
    "analytic/Erdos787Analytic/Sub350DblEta.lean": "Erdos787Analytic.Sub350DblEta",
    "analytic/Erdos787Analytic/Sub351Rank1Form.lean": "Erdos787Analytic.Sub351Rank1Form",
    "analytic/Erdos787Analytic/Sub352Capstone3.lean": "Erdos787Analytic.Sub352Capstone3",
    "analytic/Erdos787Analytic/Sub353Capstone5.lean": "Erdos787Analytic.Sub353Capstone5",
    "analytic/Erdos787Analytic/Sub354Capstone4.lean": "Erdos787Analytic.Sub354Capstone4",
    "analytic/Erdos787Analytic/Sub355DblEta2.lean": "Erdos787Analytic.Sub355DblEta2",
    "analytic/Erdos787Analytic/Sub356HlogInv.lean": "Erdos787Analytic.Sub356HlogInv",
    "analytic/Erdos787Analytic/Sub357RothInput.lean": "Erdos787Analytic.Sub357RothInput",
    "analytic/Erdos787Analytic/Sub358BohrUpper.lean": "Erdos787Analytic.Sub358BohrUpper",
    "analytic/Erdos787Analytic/Sub359Rank1Iter.lean": "Erdos787Analytic.Sub359Rank1Iter",
    "analytic/Erdos787Analytic/Sub360RepairAdj.lean": "Erdos787Analytic.Sub360RepairAdj",
    "analytic/Erdos787Analytic/Sub361Capstone6.lean": "Erdos787Analytic.Sub361Capstone6",
    "analytic/Erdos787Analytic/Sub365Audit.lean": "Erdos787Analytic.Sub365Audit",
    "analytic/Erdos787Analytic/Sub366Bridge.lean": "Erdos787Analytic.Sub366Bridge",
    "analytic/Erdos787Analytic/Sub367Eta.lean": "Erdos787Analytic.Sub367Eta",
    "analytic/Erdos787Analytic/Sub368RankSplit.lean": "Erdos787Analytic.Sub368RankSplit",
    "analytic/Erdos787Analytic/Sub369Rank2Red.lean": "Erdos787Analytic.Sub369Rank2Red",
    "analytic/Erdos787Analytic/Sub370WeightedAt.lean": "Erdos787Analytic.Sub370WeightedAt",
    "analytic/Erdos787Analytic/Sub371Stage2Preserved.lean": "Erdos787Analytic.Sub371Stage2Preserved",
    "analytic/Erdos787Analytic/Sub372RankCap.lean": "Erdos787Analytic.Sub372RankCap",
    "analytic/Erdos787Analytic/Sub373AuditRepair.lean": "Erdos787Analytic.Sub373AuditRepair",
    "analytic/Erdos787Analytic/Sub374Realize278.lean": "Erdos787Analytic.Sub374Realize278",
    "analytic/Erdos787Analytic/Sub375Capstone8.lean": "Erdos787Analytic.Sub375Capstone8",
    "analytic/Erdos787Analytic/Sub376RothDichotomy.lean": "Erdos787Analytic.Sub376RothDichotomy",
    "analytic/Erdos787Analytic/Sub377DomInput.lean": "Erdos787Analytic.Sub377DomInput",
    "analytic/Erdos787Analytic/Sub378Rank1Term.lean": "Erdos787Analytic.Sub378Rank1Term",
    "analytic/Erdos787Analytic/Sub379Capstone9.lean": "Erdos787Analytic.Sub379Capstone9",
    "analytic/Erdos787Analytic/Sub380Packaging.lean": "Erdos787Analytic.Sub380Packaging",
    "analytic/Erdos787Analytic/Sub381DomConv.lean": "Erdos787Analytic.Sub381DomConv",
    "analytic/Erdos787Analytic/Sub382SmallRoth.lean": "Erdos787Analytic.Sub382SmallRoth",
    "analytic/Erdos787Analytic/Sub383Repair278.lean": "Erdos787Analytic.Sub383Repair278",
    "analytic/Erdos787Analytic/Sub384Hfit.lean": "Erdos787Analytic.Sub384Hfit",
    "analytic/Erdos787Analytic/Sub385Capstone10.lean": "Erdos787Analytic.Sub385Capstone10",
    "analytic/Erdos787Analytic/Sub386DomConv283.lean": "Erdos787Analytic.Sub386DomConv283",
    "analytic/Erdos787Analytic/Sub387SmallRoth283.lean": "Erdos787Analytic.Sub387SmallRoth283",
    "analytic/Erdos787Analytic/Sub388Repair283.lean": "Erdos787Analytic.Sub388Repair283",
    "analytic/Erdos787Analytic/Sub389Hfit283.lean": "Erdos787Analytic.Sub389Hfit283",
    "analytic/Erdos787Analytic/Sub390Capstone11.lean": "Erdos787Analytic.Sub390Capstone11",
    "analytic/Erdos787Analytic/Sub391DomPackaging.lean": "Erdos787Analytic.Sub391DomPackaging",
    "analytic/Erdos787Analytic/Sub392Repair283.lean": "Erdos787Analytic.Sub392Repair283",
    "analytic/Erdos787Analytic/Sub393Hfit283.lean": "Erdos787Analytic.Sub393Hfit283",
    "analytic/Erdos787Analytic/Sub394SmallRoth283.lean": "Erdos787Analytic.Sub394SmallRoth283",
    "analytic/Erdos787Analytic/Sub395Capstone12.lean": "Erdos787Analytic.Sub395Capstone12",
    "analytic/Erdos787Analytic/Sub396Repair283Full.lean": "Erdos787Analytic.Sub396Repair283Full",
    "analytic/Erdos787Analytic/Sub397SmallRoth283Full.lean": "Erdos787Analytic.Sub397SmallRoth283Full",
    "analytic/Erdos787Analytic/Sub398DomPackaging285.lean": "Erdos787Analytic.Sub398DomPackaging285",
    "analytic/Erdos787Analytic/Sub399Capstone13.lean": "Erdos787Analytic.Sub399Capstone13",
    "analytic/Erdos787Analytic/Sub400Hfit283Full.lean": "Erdos787Analytic.Sub400Hfit283Full",
    "analytic/Erdos787Analytic/Sub401Endpoint.lean": "Erdos787Analytic.Sub401Endpoint",
    "analytic/Erdos787Analytic/Sub402WeightedAt.lean": "Erdos787Analytic.Sub402WeightedAt",
    "analytic/Erdos787Analytic/Sub403Roth271.lean": "Erdos787Analytic.Sub403Roth271",
    "analytic/Erdos787Analytic/Sub404Adjusted403.lean": "Erdos787Analytic.Sub404Adjusted403",
    "analytic/Erdos787Analytic/Sub405Local403.lean": "Erdos787Analytic.Sub405Local403",
    "analytic/Erdos787Analytic/Sub406Step403.lean": "Erdos787Analytic.Sub406Step403",
    "analytic/Erdos787Analytic/Sub407WeightedSub.lean": "Erdos787Analytic.Sub407WeightedSub",
    "analytic/Erdos787Analytic/Sub408Constants.lean": "Erdos787Analytic.Sub408Constants",
    "analytic/Erdos787Analytic/Sub409Slicing.lean": "Erdos787Analytic.Sub409Slicing",
    "analytic/Erdos787Analytic/Sub410Iteration.lean": "Erdos787Analytic.Sub410Iteration",
    "analytic/Erdos787Analytic/Sub411ArbitraryBox.lean": "Erdos787Analytic.Sub411ArbitraryBox",
    "analytic/Erdos787Analytic/Sub412KMFinal.lean": "Erdos787Analytic.Sub412KMFinal",
    "analytic/Erdos787Analytic/Sub413HsmallTest.lean": "Erdos787Analytic.Sub413HsmallTest",
    "analytic/Erdos787Analytic/Sub414WeightedRge2.lean": "Erdos787Analytic.Sub414WeightedRge2",
    "analytic/Erdos787Analytic/Sub415WeightedFourier.lean": "Erdos787Analytic.Sub415WeightedFourier",
    "analytic/Erdos787Analytic/Sub416WeightedCheck.lean": "Erdos787Analytic.Sub416WeightedCheck",
    "analytic/Erdos787Analytic/Sub417SignedMain.lean": "Erdos787Analytic.Sub417SignedMain",
    "analytic/Erdos787Analytic/Sub418TripleTau.lean": "Erdos787Analytic.Sub418TripleTau",
    "analytic/Erdos787Analytic/Sub419CoreS.lean": "Erdos787Analytic.Sub419CoreS",
    "analytic/Erdos787Analytic/Sub420Propagate.lean": "Erdos787Analytic.Sub420Propagate",
    "analytic/Erdos787Analytic/Sub421AvgPair1.lean": "Erdos787Analytic.Sub421AvgPair1",
    "analytic/Erdos787Analytic/Sub422InsideHunt.lean": "Erdos787Analytic.Sub422InsideHunt",
    "analytic/Erdos787Analytic/Sub423Decay.lean": "Erdos787Analytic.Sub423Decay",
    "analytic/Erdos787Analytic/Sub424Kernel.lean": "Erdos787Analytic.Sub424Kernel",
    "analytic/Erdos787Analytic/Sub425Inside424.lean": "Erdos787Analytic.Sub425Inside424",
    "analytic/Erdos787Analytic/Sub426Window425.lean": "Erdos787Analytic.Sub426Window425",
    "analytic/Erdos787Analytic/Sub427Drop425.lean": "Erdos787Analytic.Sub427Drop425",
    "analytic/Erdos787Analytic/Sub428Delete425.lean": "Erdos787Analytic.Sub428Delete425",
    "analytic/Erdos787Analytic/Sub429Obstruction425.lean": "Erdos787Analytic.Sub429Obstruction425",
    "analytic/Erdos787Analytic/Sub430Logic429.lean": "Erdos787Analytic.Sub430Logic429",
    "analytic/Erdos787Analytic/Sub431Faces429.lean": "Erdos787Analytic.Sub431Faces429",
    "analytic/Erdos787Analytic/Sub432WFamily.lean": "Erdos787Analytic.Sub432WFamily",
    "analytic/Erdos787Analytic/Sub433AntiW.lean": "Erdos787Analytic.Sub433AntiW",
    "analytic/Erdos787Analytic/Sub434Parallelogram.lean": "Erdos787Analytic.Sub434Parallelogram",
    "analytic/Erdos787Analytic/Sub435Gram435.lean": "Erdos787Analytic.Sub435Gram435",
    "analytic/Erdos787Analytic/Sub436Prefix435.lean": "Erdos787Analytic.Sub436Prefix435",
    "analytic/Erdos787Analytic/Sub437Scaled435.lean": "Erdos787Analytic.Sub437Scaled435",
    "analytic/Erdos787Analytic/Sub438Trim.lean": "Erdos787Analytic.Sub438Trim",
    "analytic/Erdos787Analytic/Sub439C2Audit.lean": "Erdos787Analytic.Sub439C2Audit",
    "analytic/Erdos787Analytic/Sub440Config.lean": "Erdos787Analytic.Sub440Config",
    "analytic/Erdos787Analytic/Sub441GraphInd.lean": "Erdos787Analytic.Sub441GraphInd",
    "analytic/Erdos787Analytic/Sub443Sampler.lean": "Erdos787Analytic.Sub443Sampler",
    "analytic/Erdos787Analytic/Sub444Assembly.lean": "Erdos787Analytic.Sub444Assembly",
    "analytic/Erdos787Analytic/Sub445G2k.lean": "Erdos787Analytic.Sub445G2k",
    "analytic/Erdos787Analytic/Sub446Cor.lean": "Erdos787Analytic.Sub446Cor",
    "analytic/Erdos787Analytic/Sub447Scales.lean": "Erdos787Analytic.Sub447Scales",
    "analytic/Erdos787Analytic/Sub448Recentre.lean": "Erdos787Analytic.Sub448Recentre",
    "analytic/Erdos787Analytic/Sub449OutSpan.lean": "Erdos787Analytic.Sub449OutSpan",
    "analytic/Erdos787Analytic/Sub450RankStep.lean": "Erdos787Analytic.Sub450RankStep",
    "analytic/Erdos787Analytic/Sub451Pair442.lean": "Erdos787Analytic.Sub451Pair442",
    "analytic/Erdos787Analytic/Sub452Sampler438.lean": "Erdos787Analytic.Sub452Sampler438",
    "analytic/Erdos787Analytic/Sub453Coset.lean": "Erdos787Analytic.Sub453Coset",
    "analytic/Erdos787Analytic/Sub454Final.lean": "Erdos787Analytic.Sub454Final",
    "analytic/Erdos787Analytic/Sub455Init.lean": "Erdos787Analytic.Sub455Init",
    "analytic/Erdos787Analytic/Sub456OutSpan.lean": "Erdos787Analytic.Sub456OutSpan",
    "analytic/Erdos787Analytic/Sub457Iter.lean": "Erdos787Analytic.Sub457Iter",
    "analytic/Erdos787Analytic/Sub458OutSpan.lean": "Erdos787Analytic.Sub458OutSpan",
    "analytic/Erdos787Analytic/Sub459Width.lean": "Erdos787Analytic.Sub459Width",
    "analytic/Erdos787Analytic/Sub460Terminal.lean": "Erdos787Analytic.Sub460Terminal",
    "analytic/Erdos787Analytic/Sub461Iter.lean": "Erdos787Analytic.Sub461Iter",
    "analytic/Erdos787Analytic/Sub462Final.lean": "Erdos787Analytic.Sub462Final",
    "analytic/Erdos787Analytic/Sub463LayerCake.lean": "Erdos787Analytic.Sub463LayerCake",
    "analytic/Erdos787Analytic/Sub464Final.lean": "Erdos787Analytic.Sub464Final",
    "analytic/Erdos787Analytic/Sub465LayerCake.lean": "Erdos787Analytic.Sub465LayerCake",
    "analytic/Erdos787Analytic/Sub466Dichotomy.lean": "Erdos787Analytic.Sub466Dichotomy",
    "analytic/Erdos787Analytic/Sub467Terminal.lean": "Erdos787Analytic.Sub467Terminal",
    "analytic/Erdos787Analytic/Sub468Final.lean": "Erdos787Analytic.Sub468Final",
    "analytic/Erdos787Analytic/Sub469Terminal.lean": "Erdos787Analytic.Sub469Terminal",
    "analytic/Erdos787Analytic/Sub470Final.lean": "Erdos787Analytic.Sub470Final",
    "analytic/Erdos787Analytic/Sub471Sampler.lean": "Erdos787Analytic.Sub471Sampler",
    "analytic/Erdos787Analytic/Sub472Stepspec.lean": "Erdos787Analytic.Sub472Stepspec",
    "analytic/Erdos787Analytic/Sub473Coset.lean": "Erdos787Analytic.Sub473Coset",
    "analytic/Erdos787Analytic/Sub474Vol.lean": "Erdos787Analytic.Sub474Vol",
    "analytic/Erdos787Analytic/Sub475TauE.lean": "Erdos787Analytic.Sub475TauE",
    "analytic/Erdos787Analytic/Sub477Equip.lean": "Erdos787Analytic.Sub477Equip",
    "analytic/Erdos787Analytic/Sub478Parseval.lean": "Erdos787Analytic.Sub478Parseval",
    "analytic/Erdos787Analytic/Sub479KM.lean": "Erdos787Analytic.Sub479KM",
    "analytic/Erdos787Analytic/Sub480Sharp.lean": "Erdos787Analytic.Sub480Sharp",
    "analytic/Erdos787Analytic/Sub481Ledger.lean": "Erdos787Analytic.Sub481Ledger",
    "analytic/Erdos787Analytic/Sub483Dd.lean": "Erdos787Analytic.Sub483Dd",
    "analytic/Erdos787Analytic/Sub484Mass.lean": "Erdos787Analytic.Sub484Mass",
    "analytic/Erdos787Analytic/Sub485Prodcond.lean": "Erdos787Analytic.Sub485Prodcond",
    "analytic/Erdos787Analytic/Sub486Fibre.lean": "Erdos787Analytic.Sub486Fibre",
    "analytic/Erdos787Analytic/Sub487Rowl2.lean": "Erdos787Analytic.Sub487Rowl2",
    "analytic/Erdos787Analytic/Sub488Sub201.lean": "Erdos787Analytic.Sub488Sub201",
    "analytic/Erdos787Analytic/Sub489Paley.lean": "Erdos787Analytic.Sub489Paley",
    "analytic/Erdos787Analytic/Sub490Weighted.lean": "Erdos787Analytic.Sub490Weighted",
    "analytic/Erdos787Analytic/Sub491Reach.lean": "Erdos787Analytic.Sub491Reach",
    "analytic/Erdos787Analytic/Sub492Bent.lean": "Erdos787Analytic.Sub492Bent",
    "analytic/Erdos787Analytic/Sub493First.lean": "Erdos787Analytic.Sub493First",
    "analytic/Erdos787Analytic/Sub494R0.lean": "Erdos787Analytic.Sub494R0",
    "analytic/Erdos787Analytic/Sub495Gain.lean": "Erdos787Analytic.Sub495Gain",
    "analytic/Erdos787Analytic/Sub496Gap.lean": "Erdos787Analytic.Sub496Gap",
    "analytic/Erdos787Analytic/Sub497Hno.lean": "Erdos787Analytic.Sub497Hno",
    "analytic/Erdos787Analytic/Sub498Fibreuni.lean": "Erdos787Analytic.Sub498Fibreuni",
    "analytic/Erdos787Analytic/Sub499Sampler.lean": "Erdos787Analytic.Sub499Sampler",
    "analytic/Erdos787Analytic/Sub500Inside.lean": "Erdos787Analytic.Sub500Inside",
    "analytic/Erdos787Analytic/Sub501Ytransfer.lean": "Erdos787Analytic.Sub501Ytransfer",
    "analytic/Erdos787Analytic/Sub502Ysearch.lean": "Erdos787Analytic.Sub502Ysearch",
    "analytic/Erdos787Analytic/Sub503Transfer.lean": "Erdos787Analytic.Sub503Transfer",
    "analytic/Erdos787Analytic/Sub504Equi.lean": "Erdos787Analytic.Sub504Equi",
    "analytic/Erdos787Analytic/Sub505Basis.lean": "Erdos787Analytic.Sub505Basis",
    "analytic/Erdos787Analytic/Sub506Gap.lean": "Erdos787Analytic.Sub506Gap",
    "analytic/Erdos787Analytic/Sub507Uniform.lean": "Erdos787Analytic.Sub507Uniform",
    "analytic/Erdos787Analytic/Sub508Maxrel.lean": "Erdos787Analytic.Sub508Maxrel",
    "analytic/Erdos787Analytic/Sub509Assemble.lean": "Erdos787Analytic.Sub509Assemble",
    "analytic/Erdos787Analytic/Sub510Fibre.lean": "Erdos787Analytic.Sub510Fibre",
    "analytic/Erdos787Analytic/Sub511Defect.lean": "Erdos787Analytic.Sub511Defect",
    "analytic/Erdos787Analytic/Sub512Uniform2.lean": "Erdos787Analytic.Sub512Uniform2",
    "analytic/Erdos787Analytic/Sub513Prop.lean": "Erdos787Analytic.Sub513Prop",
    "analytic/Erdos787Analytic/Sub514Freiman.lean": "Erdos787Analytic.Sub514Freiman",
    "analytic/Erdos787Analytic/Sub515Dom.lean": "Erdos787Analytic.Sub515Dom",
    "analytic/Erdos787Analytic/Sub516Ssv.lean": "Erdos787Analytic.Sub516Ssv",
    "analytic/Erdos787Analytic/Sub517Stanley.lean": "Erdos787Analytic.Sub517Stanley",
    "analytic/Erdos787Analytic/Sub518Evens.lean": "Erdos787Analytic.Sub518Evens",
    "analytic/Erdos787Analytic/Sub519Dom2.lean": "Erdos787Analytic.Sub519Dom2",
    "analytic/Erdos787Analytic/Sub520Equi2.lean": "Erdos787Analytic.Sub520Equi2",
    "analytic/Erdos787Analytic/Sub521Gapcon.lean": "Erdos787Analytic.Sub521Gapcon",
    "analytic/Erdos787Analytic/Sub522Freiman2.lean": "Erdos787Analytic.Sub522Freiman2",
    "analytic/Erdos787Analytic/Sub523Cover.lean": "Erdos787Analytic.Sub523Cover",
    "analytic/Erdos787Analytic/Sub524Equidpiece.lean": "Erdos787Analytic.Sub524Equidpiece",
    "analytic/Erdos787Analytic/Sub525Dens.lean": "Erdos787Analytic.Sub525Dens",
    "analytic/Erdos787Analytic/Sub526Equid.lean": "Erdos787Analytic.Sub526Equid",
    "analytic/Erdos787Analytic/Sub527Row.lean": "Erdos787Analytic.Sub527Row",
    "analytic/Erdos787Analytic/Sub528Equid491.lean": "Erdos787Analytic.Sub528Equid491",
    "analytic/Erdos787Analytic/Sub529Dens490.lean": "Erdos787Analytic.Sub529Dens490",
    "analytic/Erdos787Analytic/Sub532Suen.lean": "Erdos787Analytic.Sub532Suen",
    "analytic/Erdos787Analytic/Sub533Stage.lean": "Erdos787Analytic.Sub533Stage",
    "analytic/Erdos787Analytic/Sub534Suen2.lean": "Erdos787Analytic.Sub534Suen2",
    "analytic/Erdos787Analytic/Sub535Dens490km.lean": "Erdos787Analytic.Sub535Dens490km",
    "analytic/Erdos787Analytic/Sub536Moment.lean": "Erdos787Analytic.Sub536Moment",
    "analytic/Erdos787Analytic/Sub537Km492.lean": "Erdos787Analytic.Sub537Km492",
    "analytic/Erdos787Analytic/Sub538Dens489.lean": "Erdos787Analytic.Sub538Dens489",
    "analytic/Erdos787Analytic/Sub539Equid.lean": "Erdos787Analytic.Sub539Equid",
    "analytic/Erdos787Analytic/Sub540Moment2.lean": "Erdos787Analytic.Sub540Moment2",
    "analytic/Erdos787Analytic/Sub541Pull.lean": "Erdos787Analytic.Sub541Pull",
    "analytic/Erdos787Analytic/Sub542Marg.lean": "Erdos787Analytic.Sub542Marg",
    "analytic/Erdos787Analytic/Sub543Pullstep.lean": "Erdos787Analytic.Sub543Pullstep",
    "analytic/Erdos787Analytic/Sub544Equid2.lean": "Erdos787Analytic.Sub544Equid2",
    "analytic/Erdos787Analytic/Sub545Dom.lean": "Erdos787Analytic.Sub545Dom",
    "analytic/Erdos787Analytic/Sub546Variance.lean": "Erdos787Analytic.Sub546Variance",
    "analytic/Erdos787Analytic/Sub547Rowkept.lean": "Erdos787Analytic.Sub547Rowkept",
    "analytic/Erdos787Analytic/Sub548Moment495.lean": "Erdos787Analytic.Sub548Moment495",
    "analytic/Erdos787Analytic/Sub549Spectral.lean": "Erdos787Analytic.Sub549Spectral",
    "analytic/Erdos787Analytic/Sub550Moment546.lean": "Erdos787Analytic.Sub550Moment546",
    "analytic/Erdos787Analytic/Sub551Theta.lean": "Erdos787Analytic.Sub551Theta",
    "analytic/Erdos787Analytic/Sub552Thin.lean": "Erdos787Analytic.Sub552Thin",
    "analytic/Erdos787Analytic/Sub553Ledger.lean": "Erdos787Analytic.Sub553Ledger",
    "analytic/Erdos787Analytic/Sub554Thetafalse.lean": "Erdos787Analytic.Sub554Thetafalse",
    "analytic/Erdos787Analytic/Sub555Rowgain.lean": "Erdos787Analytic.Sub555Rowgain",
    "analytic/Erdos787Analytic/Sub556C2gain.lean": "Erdos787Analytic.Sub556C2gain",
    "analytic/Erdos787Analytic/Sub557ThetaKM.lean": "Erdos787Analytic.Sub557ThetaKM",
    "analytic/Erdos787Analytic/Sub558Recentre.lean": "Erdos787Analytic.Sub558Recentre",
    "analytic/Erdos787Analytic/Sub559Iter.lean": "Erdos787Analytic.Sub559Iter",
    "analytic/Erdos787Analytic/Sub560Maxshift.lean": "Erdos787Analytic.Sub560Maxshift",
    "analytic/Erdos787Analytic/Sub561Stepspec.lean": "Erdos787Analytic.Sub561Stepspec",
    "analytic/Erdos787Analytic/Sub562Rowcarrier.lean": "Erdos787Analytic.Sub562Rowcarrier",
    "analytic/Erdos787Analytic/Sub563Endpoint.lean": "Erdos787Analytic.Sub563Endpoint",
    "analytic/Erdos787Analytic/Sub564Rowgainfalse.lean": "Erdos787Analytic.Sub564Rowgainfalse",
    "analytic/Erdos787Analytic/Sub565Weighteddef.lean": "Erdos787Analytic.Sub565Weighteddef",
    "analytic/Erdos787Analytic/Sub566Weighted498.lean": "Erdos787Analytic.Sub566Weighted498",
    "analytic/Erdos787Analytic/Sub567Dyadic.lean": "Erdos787Analytic.Sub567Dyadic",
    "analytic/Erdos787Analytic/Sub568Greedy.lean": "Erdos787Analytic.Sub568Greedy",
    "analytic/Erdos787Analytic/Sub569UyarLocal.lean": "Erdos787Analytic.Sub569UyarLocal",
    "analytic/Erdos787Analytic/Sub569UyarWindows.lean": "Erdos787Analytic.Sub569UyarWindows",
    "analytic/Erdos787Analytic/Sub569Relative.lean": "Erdos787Analytic.Sub569Relative",
    "analytic/Erdos787Analytic/Sub569Cost.lean": "Erdos787Analytic.Sub569Cost",
    "analytic/Erdos787Analytic/Sub569Transfer.lean": "Erdos787Analytic.Sub569Transfer",
    "analytic/Erdos787Analytic/Sub569Increment.lean": "Erdos787Analytic.Sub569Increment",
    "analytic/Erdos787Analytic/Sub569Grid.lean": "Erdos787Analytic.Sub569Grid",
    "analytic/Erdos787Analytic/Sub569Row.lean": "Erdos787Analytic.Sub569Row",
    "analytic/Erdos787Analytic/Sub569Trim.lean": "Erdos787Analytic.Sub569Trim",
    "analytic/Erdos787Analytic/Sub569Terminal.lean": "Erdos787Analytic.Sub569Terminal",
    "analytic/Erdos787Analytic/Sub569Select.lean": "Erdos787Analytic.Sub569Select",
    "analytic/Erdos787Analytic/Sub569Orbit.lean": "Erdos787Analytic.Sub569Orbit",
    "analytic/Erdos787Analytic/Sub569Num.lean": "Erdos787Analytic.Sub569Num",
    "analytic/Erdos787Analytic/Sub569Carrier.lean": "Erdos787Analytic.Sub569Carrier",
    "analytic/Erdos787Analytic/Sub569Iter.lean": "Erdos787Analytic.Sub569Iter",
    "analytic/Erdos787Analytic/Sub569Step.lean": "Erdos787Analytic.Sub569Step",
    "analytic/Erdos787Analytic/Sub362W270Norm.lean": "Erdos787Analytic.Sub362W270Norm",
    "analytic/Erdos787Analytic/Sub363DblEta3.lean": "Erdos787Analytic.Sub363DblEta3",
    "analytic/Erdos787Analytic/Sub364Roth277.lean": "Erdos787Analytic.Sub364Roth277",
    "analytic/Erdos787Analytic/Sub161HstepDischarge.lean": "Erdos787Analytic.Sub161HstepDischarge",
    "analytic/Erdos787Analytic/Sub169Hp1Midpoint.lean": "Erdos787Analytic.Sub169Hp1Midpoint",
    "analytic/Erdos787Analytic/BohrSets.lean": "Erdos787Analytic.BohrSets",
    "analytic/Erdos787Analytic/BohrCovering.lean": "Erdos787Analytic.BohrCovering",
    "analytic/Erdos787Analytic/BohrRegular.lean": "Erdos787Analytic.BohrRegular",
    "analytic/Erdos787Analytic/FourierSmoothing.lean": "Erdos787Analytic.FourierSmoothing",
    "analytic/Erdos787Analytic/RelativeChang.lean": "Erdos787Analytic.RelativeChang",
    "analytic/Erdos787Analytic/RelativeEntropy.lean": "Erdos787Analytic.RelativeEntropy",
    "analytic/Erdos787Analytic/RelativeCloseness.lean": "Erdos787Analytic.RelativeCloseness",
    "analytic/Erdos787Analytic/RelativeMeasure.lean": "Erdos787Analytic.RelativeMeasure",
    "analytic/Erdos787Analytic/BohrWeight.lean": "Erdos787Analytic.BohrWeight",
    "analytic/Erdos787Analytic/SandersAssembly.lean": "Erdos787Analytic.SandersAssembly",
    "analytic/Erdos787Analytic/A5DefectInterface.lean": "Erdos787Analytic.A5DefectInterface",
    "analytic/Erdos787Analytic/FiniteFourier.lean": "Erdos787Analytic.FiniteFourier",
    "analytic/Erdos787Analytic/FourierConvolution.lean": "Erdos787Analytic.FourierConvolution",
    "analytic/Erdos787Analytic/ChangDissociated.lean": "Erdos787Analytic.ChangDissociated",
    "analytic/Erdos787Analytic/FiniteEntropy.lean": "Erdos787Analytic.FiniteEntropy",
    "analytic/Erdos787Analytic/CoordinateFibers.lean": "Erdos787Analytic.CoordinateFibers",
    "analytic/Erdos787Analytic/ChangEntropyIncrement.lean": "Erdos787Analytic.ChangEntropyIncrement",
    "analytic/Erdos787Analytic/BernsteinChang.lean": "Erdos787Analytic.BernsteinChang",
    "analytic/Erdos787Analytic/Sub570ChangGeneral.lean": "Erdos787Analytic.Sub570ChangGeneral",
    "analytic/Erdos787Analytic/Sub571W1.lean": "Erdos787Analytic.Sub571W1",
    "analytic/Erdos787Analytic/Sub572W2W3.lean": "Erdos787Analytic.Sub572W2W3",
    "analytic/Erdos787Analytic/Sub573Retention.lean": "Erdos787Analytic.Sub573Retention",
    "analytic/Erdos787Analytic/Sub574RetentionStage2.lean": "Erdos787Analytic.Sub574RetentionStage2",
    "analytic/Erdos787Analytic/Sub575RetentionStage3.lean": "Erdos787Analytic.Sub575RetentionStage3",
    "analytic/Erdos787Analytic/OneThirteenthCumulative.lean": "Erdos787Analytic.OneThirteenthCumulative",
}
LEAN_MODULES = PURE_LEAN_MODULES + list(MATHLIB_LEAN_MODULES)

ANALYTIC_LEAN_ROOT = os.path.join(ROOT, "proofs", "analytic")

LEAN_AXIOM_PROBES = {
    "AsymptoticClosureStandalone.lean": [
        "Erdos787AsymptoticClosure.dd_same_coset_drop",
        "Erdos787AsymptoticClosure.ddVecs_sum_avoiding_bound",
        "Erdos787AsymptoticClosure.ddIntSet_props",
        "Erdos787AsymptoticClosure.dd5_count_l37_eq",
        "Erdos787AsymptoticClosure.box8_sum_eq_ddCountAux",
        "Erdos787AsymptoticClosure.ddCountAux_le_ddVecs",
        "Erdos787AsymptoticClosure.dd_beats_quadratic_explicit",
        "Erdos787AsymptoticClosure.ruzsa_beats_quadratic_explicit",
        "Erdos787AsymptoticClosure.ruzsa_quasipolynomial_nat",
    ],
    "ConditionedLowerBoundArithmetic.lean": [
        "Erdos787LowerBound.rank_width_budget",
        "Erdos787LowerBound.branch_rank_ledger",
        "Erdos787LowerBound.branch_rank_from_logs",
        "Erdos787LowerBound.full_volume_budget",
        "Erdos787LowerBound.full_volume_from_logs",
        "Erdos787LowerBound.width_steps_from_logs",
        "Erdos787LowerBound.full_volume_from_local_logs",
        "Erdos787LowerBound.iteration_rank_width_ledger",
        "Erdos787LowerBound.full_volume_from_log2_local_logs",
        "Erdos787LowerBound.full_volume_from_log2_iteration",
        "Erdos787LowerBound.log2_scale_cube_le",
        "Erdos787LowerBound.log2_scaled_cube_le",
        "Erdos787LowerBound.rootScale_bounds",
        "Erdos787LowerBound.exponent_conversion",
        "Erdos787LowerBound.exponent_conversion_with_constant",
        "Erdos787LowerBound.rounded_scale_conversion",
        "Erdos787LowerBound.rounded_scale_conversion_with_constant",
    ],
    "analytic/Erdos787Analytic/GraphCount.lean": [
        "Erdos787Analytic.one_sub_mul_le_pow",
        "Erdos787Analytic.row_degree_product_lower",
        "Erdos787Analytic.finite_weighted_good_lower",
        "Erdos787Analytic.good_rows_weighted_average_lower",
        "Erdos787Analytic.weighted_biUnion_mass_le",
        "Erdos787Analytic.weighted_good_mass_lower",
        "Erdos787Analytic.sink_split_good_rows_lower",
        "Erdos787Analytic.centered_sum_error_budget",
        "Erdos787Analytic.weighted_moment_lower_tail",
        "Erdos787Analytic.list_prod_le_pow_length",
        "Erdos787Analytic.list_prod_le_pow_of_length",
        "Erdos787Analytic.normalized_factor_product_bound",
        "Erdos787Analytic.normalized_indicator_factor_bounds",
        "Erdos787Analytic.normalized_indicator_list_product_bound",
        "Erdos787Analytic.sourcePairGridMoment_eq_centeredBlockMoment",
        "Erdos787Analytic.sourcePairGridMoment_nonneg",
        "Erdos787Analytic.uniformSourcePairGridMoment_nonneg",
        "Erdos787Analytic.uniformSourcePairGridMoment_eq_block_average",
        "Erdos787Analytic.uniformRowGramMoment_eq_sourcePairGridMoment",
        "Erdos787Analytic.uniformRowGramMoment_nonneg",
        "Erdos787Analytic.uniformGridRawMoment_one_tensor_eq_two",
        "Erdos787Analytic.uniformWeight_prod_eq",
        "Erdos787Analytic.uniformU2Norm_sq_eq_moment_root",
        "Erdos787Analytic.uniformU2Norm_sq_le_implies_moment_le",
        "Erdos787Analytic.uniform_centered_block_moment_bound_of_u2_test",
        "Erdos787Analytic.centeredKernelBlock_pair_eq_square",
        "Erdos787Analytic.uniformSourceFourGridMoment_nonneg",
        "Erdos787Analytic.uniformSourceFourGridMoment_eq_block_fourth_average",
        "Erdos787Analytic.uniformU4Norm_nonneg",
        "Erdos787Analytic.uniformU4Norm_rpow_eq_moment",
        "Erdos787Analytic.uniformU4Norm_le_implies_moment_le",
        "Erdos787Analytic.uniformWeight_fin_fun_eq_prod",
        "Erdos787Analytic.uniformGridRawMoment_eq_source_block",
        "Erdos787Analytic.uniformGridRawMoment_transpose",
        "Erdos787Analytic.finite_weighted_lq_root_mono",
        "Erdos787Analytic.uniform_centered_block_moment_root_mono",
        "Erdos787Analytic.uniform_centered_block_norm_source_mono",
        "Erdos787Analytic.uniformCenteredBlockMomentNN_eq_gridRawMoment",
        "Erdos787Analytic.uniformCenteredBlockMomentNN_transpose",
        "Erdos787Analytic.uniform_centered_block_norm_sink_mono",
        "Erdos787Analytic.uniform_centered_block_grid_norm_source_mono",
        "Erdos787Analytic.uniform_centered_block_grid_norm_sink_mono",
        "Erdos787Analytic.uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal",
        "Erdos787Analytic.uniformCenteredBlockMomentNN_eq_gridRawMoment_of_nonneg",
        "Erdos787Analytic.uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal_of_nonneg",
        "Erdos787Analytic.uniformGridRawNormReal_source_mono_of_nonneg",
        "Erdos787Analytic.uniformGridRawNormReal_transpose",
        "Erdos787Analytic.uniformGridRawNormReal_sink_mono_of_nonneg",
        "Erdos787Analytic.uniformGridRawNormReal_mono_of_nonneg",
        "Erdos787Analytic.uniformGridRawMoment_one_eq_rowMeanMoment",
        "Erdos787Analytic.uniformRowMean_lq_norm_le_larger_grid",
        "Erdos787Analytic.uniformU2Norm_eq_uniformCenteredBlockGridNormReal",
        "Erdos787Analytic.uniformU4Norm_eq_uniformCenteredBlockGridNormReal",
        "Erdos787Analytic.uniformU4Norm_le_of_larger_even_grid",
        "Erdos787Analytic.finite_nnreal_two_moment_interpolation",
        "Erdos787Analytic.finite_weighted_nnreal_two_moment_interpolation",
        "Erdos787Analytic.finite_weighted_nnreal_two_moment_root_interpolation",
        "Erdos787Analytic.uniform_centered_block_two_moment_interpolation",
        "Erdos787Analytic.uniform_centered_block_moment_root_le_of_u2_u4",
        "Erdos787Analytic.uniform_centered_block_lq_root_le_of_u2_u4",
        "Erdos787Analytic.uniform_centered_block_lq_root_le_of_u2_u4_weight",
        "Erdos787Analytic.finite_weighted_concave_power_bound",
        "Erdos787Analytic.finite_weighted_holder_tilt_bound",
        "Erdos787Analytic.finite_weighted_bounded_lq_norm",
        "Erdos787Analytic.finite_weighted_bounded_norm_of_mean_bound",
        "Erdos787Analytic.finite_weighted_holder",
        "Erdos787Analytic.finite_weighted_four_holder",
        "Erdos787Analytic.finite_weighted_lq_root_add_le",
        "Erdos787Analytic.finite_weighted_lq_root_finset_sum_le",
        "Erdos787Analytic.uniformU4Norm_add_le",
        "Erdos787Analytic.uniformU4Norm_neg_eq",
        "Erdos787Analytic.uniformU4Norm_sub_le",
        "Erdos787Analytic.uniformU4Norm_const_sink_eq_lq",
        "Erdos787Analytic.uniform_centered_kernel_u4_le_twice_grid",
        "Erdos787Analytic.finite_weighted_first_by_lq",
        "Erdos787Analytic.finite_conditional_weighted_lq_bound",
        "Erdos787Analytic.finite_weighted_tilt_mean_bound",
        "Erdos787Analytic.finite_nested_conditional_holder_bound",
        "Erdos787Analytic.finite_nested_conditional_holder_bound_of_tilt",
        "Erdos787Analytic.finite_weighted_average_cap",
        "Erdos787Analytic.finite_source_likelihood_tilt_cap",
        "Erdos787Analytic.finite_nested_conditional_holder_bound_of_factor_caps",
        "Erdos787Analytic.finite_nnreal_weighted_pair_abs_bound",
        "Erdos787Analytic.finite_conditioned_signed_pair_term_bound",
        "Erdos787Analytic.finite_conditioned_signed_pair_term_bound_p0",
        "Erdos787Analytic.weighted_bad_row_mass_from_moment",
        "Erdos787Analytic.uniformWeight_sum_eq_one",
        "Erdos787Analytic.weightedExpect_product",
        "Erdos787Analytic.weightedExpect_independent_copies",
        "Erdos787Analytic.uniform_bad_row_mass_from_moment",
        "Erdos787Analytic.induced_count_ratio_bound",
        "Erdos787Analytic.product_tilt_event_mass_bound",
        "Erdos787Analytic.product_tilt_bad_row_mass_from_moment",
        "Erdos787Analytic.product_tilt_bad_row_probability_from_moment",
        "Erdos787Analytic.d_branch_tilted_bad_row_probability_bound",
        "Erdos787Analytic.sinkProductDelta_eq",
        "Erdos787Analytic.sinkPairError_eq",
        "Erdos787Analytic.sinkPairError_eq_terms",
        "Erdos787Analytic.sourcePairTerms_length_le_sq",
        "Erdos787Analytic.weightedSinkPairError_eq_source_terms",
        "Erdos787Analytic.weightedSinkPairError_bound_of_pair_terms",
        "Erdos787Analytic.weightedSink_decomposition",
        "Erdos787Analytic.weightedSink_count_step",
        "Erdos787Analytic.weightedSink_count_step_of_pair_terms",
        "Erdos787Analytic.finite_kernel_sink_count_step",
        "Erdos787Analytic.finite_kernel_sink_count_step_of_pair_terms",
        "Erdos787Analytic.sink_split_count_step",
        "Erdos787Analytic.count_from_quarter_steps",
        "Erdos787Analytic.normalized_count_lower_from_steps",
    ],
    "MixedRadixParityCounterexampleStandalone.lean": [
        "Erdos787MixedRadixCounterexample.pair_values_are_distinct_and_in_host",
        "Erdos787MixedRadixCounterexample.pair_sum_is_not_in_any_layer",
    ],
    "analytic/Erdos787Analytic/OneThirteenthScale.lean": [
        "Erdos787Analytic.scale_pow_thirteen",
        "Erdos787Analytic.log_pow_thirteen",
        "Erdos787Analytic.thirteen_power_mul_le",
        "Erdos787Analytic.oneThirteenthThreshold_le_sqrt",
        "Erdos787Analytic.one_thirteenth_lower_bound",
        "Erdos787Analytic.hasOneThirteenthTransfer_mono",
        "Erdos787Analytic.HasOneThirteenthTransferAt",
        "Erdos787Analytic.HasOneThirteenthTransferScaled",
        "Erdos787Analytic.sub3_threshold_le_sqrt_exp_iff",
        "Erdos787Analytic.sub3_has_mono_C",
        "Erdos787Analytic.sub3_one_thirteenth_lower_bound_of_scaled",
        "Erdos787Analytic.sub3_one_thirteenth_lower_bound_of_at_floor",
        "Erdos787Analytic.sub3_not_has_of_C_eq_zero",
        "Erdos787Analytic.sub3_le_of_has_of_le_scale",
        "Erdos787Analytic.sub3_zero_le_of_has",
        "Erdos787Analytic.sub3_scaled_lower_bound_of_at_floor",
    ],
    "analytic/Erdos787Analytic/RelativeSamplerCore.lean": [
        "Erdos787Analytic.sampler_counting_core",
        "Erdos787Analytic.sampler_step_inequality",
        "Erdos787Analytic.sampler_iterate_bound",
        "Erdos787Analytic.sampler_iterate_budget",
    ],
    "analytic/Erdos787Analytic/DensityGainLedger.lean": [
        "Erdos787Analytic.one_add_le_exp",
        "Erdos787Analytic.log_one_add_ge_half",
        "Erdos787Analytic.gain_ledger",
    ],
    "analytic/Erdos787Analytic/ConfigurationExtraction.lean": [
        "Erdos787Analytic.card_coord_eq_le",
        "Erdos787Analytic.card_nonInjective_le",
        "Erdos787Analytic.exists_injective_of_card_gt",
    ],
    "analytic/Erdos787Analytic/ConfigurationCount.lean": [
        "Erdos787Analytic.card_goodTuples_succ",
        "Erdos787Analytic.sequential_count_lower",
        "Erdos787Analytic.configuration_count_lower",
    ],
    "analytic/Erdos787Analytic/SamplerTailInterface.lean": [
        "Erdos787Analytic.EmpiricalTailMoment",
        "Erdos787Analytic.half_good_of_tail_moment",
    ],
    "analytic/Erdos787Analytic/ChernoffStep.lean": [
        "Erdos787Analytic.SubGaussianMGF",
        "Erdos787Analytic.tail_of_subgaussian",
    ],
    "analytic/Erdos787Analytic/HoeffdingBernoulli.lean": [
        "Erdos787Analytic.subGaussianMGF_bool",
        "Erdos787Analytic.bernoulli_tail",
    ],
    "analytic/Erdos787Analytic/BoundedMGF.lean": [
        "Erdos787Analytic.exp_le_one_add_add_sq",
        "Erdos787Analytic.exp_moment_le_of_bounded",
        "Erdos787Analytic.exp_moment_le_of_bounded_le",
        "Erdos787Analytic.subGaussianMGFOn_of_bounded",
        "Erdos787Analytic.subGaussianMGFOn_of_bounded_le",
    ],
    "analytic/Erdos787Analytic/SubGaussianProduct.lean": [
        "Erdos787Analytic.subGaussianMGF_prod",
        "Erdos787Analytic.subGaussianMGFOn_prod_of_bounded",
    ],
    "analytic/Erdos787Analytic/SubGaussianMFold.lean": [
        "Erdos787Analytic.productWeight",
        "Erdos787Analytic.sumCoordinate",
        "Erdos787Analytic.subGaussianMGF_fin_prod",
    ],
    "analytic/Erdos787Analytic/SubGaussianTailOn.lean": [
        "Erdos787Analytic.tail_of_subgaussianOn",
    ],
    "analytic/Erdos787Analytic/SamplerBernsteinTail.lean": [
        "Erdos787Analytic.mgf_fin_prod_le_of_bounded",
        "Erdos787Analytic.sampler_bernstein_tail",
    ],
    "analytic/Erdos787Analytic/SamplerEmpiricalBernstein.lean": [
        "Erdos787Analytic.chernoff_filter_le_of_mgf",
        "Erdos787Analytic.empirical_bernstein_tail",
        "Erdos787Analytic.abs_sub_le_add_max_sub",
        "Erdos787Analytic.shift_le_of_abs_le",
        "Erdos787Analytic.iterate_shift_le",
        "Erdos787Analytic.sum_pow_le_card_mul_pow",
        "Erdos787Analytic.iterate_shift_le_eps",
    ],
    "analytic/Erdos787Analytic/SamplerTupleCounting.lean": [
        "Erdos787Analytic.exists_card_image_mul_fiber_ge",
        "Erdos787Analytic.exists_shift_tuple_fiber_ge",
        "Erdos787Analytic.exists_shift_tuple_ratio_ge",
    ],
    "analytic/Erdos787Analytic/SamplerMomentBound.lean": [
        "Erdos787Analytic.pow_mul_exp_neg_quarter_le",
        "Erdos787Analytic.sum_exp_neg_quarter_pow_le",
        "Erdos787Analytic.pow_le_sum_grid",
        "Erdos787Analytic.grid_sum_le",
        "Erdos787Analytic.moment_le_of_tail",
        "Erdos787Analytic.empirical_moment_le",
    ],
    "analytic/Erdos787Analytic/Sub168Iteration162.lean": [
        "Erdos787Analytic.Sub168Iteration162.iteration162",
    ],
    "analytic/Erdos787Analytic/Sub161HstepDischarge.lean": [
        "Erdos787Analytic.Sub161HstepDischarge.iteration161",
    ],
    "analytic/Erdos787Analytic/Sub166AssemblyScale.lean": [
        "Erdos787Analytic.Sub166AssemblyScale.final_conditional166",
    ],
    "analytic/Erdos787Analytic/Sub171Hp1Int.lean": [
        "Erdos787Analytic.Sub171Hp1Int.hp1_171",
    ],
    "analytic/Erdos787Analytic/Sub179Mid167.lean": [
        "Erdos787Analytic.Sub179Mid167.not_mid167Hyp179",
        "Erdos787Analytic.Sub179Mid167.mid167_of_localized_uniform_translated179",
    ],
    "analytic/Erdos787Analytic/Sub181HtHrep.lean": [
        "Erdos787Analytic.Sub181HtHrep.sub80_with_ht181",
        "Erdos787Analytic.Sub181HtHrep.hRep166_stage181",
        "Erdos787Analytic.Sub181HtHrep.final_conditional_stage181_exp",
    ],
    "analytic/Erdos787Analytic/Sub180KhypAvg.lean": [
        "Erdos787Analytic.Sub180KHyp.graph_count180",
        "Erdos787Analytic.Sub180KHyp.gram_of_avgPerIndex180",
        "Erdos787Analytic.Sub180KHyp.not_kHyp176_180",
    ],
    "analytic/Erdos787Analytic/Sub183HmcardHunif.lean": [
        "Erdos787Analytic.Sub183HMcardHunif.p_le_mul_pow_rho0160_factor8_183",
        "Erdos787Analytic.Sub183HMcardHunif.not_hMcard8_singleton1009",
        "Erdos787Analytic.Sub183HMcardHunif.ternary_not_hUnif183",
        "Erdos787Analytic.Sub183HMcardHunif.init160_weak_and_half183",
    ],
    "analytic/Erdos787Analytic/Sub190InitMid.lean": [
        "Erdos787Analytic.Sub190InitMid.hp1_prime169_from_init",
        "Erdos787Analytic.Sub190InitMid.final_conditional169_from_init",
        "Erdos787Analytic.Sub190InitMid.initMid167_of_mid167Hyp",
    ],
    "analytic/Erdos787Analytic/Sub187Extract.lean": [
        "Erdos787Analytic.Sub187Extract.hdensity_produced187",
        "Erdos787Analytic.Sub187Extract.final_conditional_produced187",
        "Erdos787Analytic.Sub187Extract.not_hBnd_of_tuple_components187",
    ],
    "analytic/Erdos787Analytic/Sub192WeakDenom.lean": [
        "Erdos787Analytic.Sub192WeakDenom.hp1_prime169_from_init_weak",
        "Erdos787Analytic.Sub192WeakDenom.final_conditional169_from_init_weak",
        "Erdos787Analytic.Sub192WeakDenom.log_Dalt186_le192",
    ],
    "analytic/Erdos787Analytic/Sub188Scaled.lean": [
        "Erdos787Analytic.Sub188Scaled.scaled_transfer_and_lower_bound188",
    ],
    "analytic/Erdos787Analytic/Sub184StageProd.lean": [
        "Erdos787Analytic.Sub184StageProd.not_stageProdExp184",
        "Erdos787Analytic.Sub184StageProd.final_conditional_produced184_exp",
        "Erdos787Analytic.Sub184StageProd.produced_package184",
    ],
    "analytic/Erdos787Analytic/Sub186Alt1Init.lean": [
        "Erdos787Analytic.Sub186Alt1Init.initMid167Weak186_of_alt1",
        "Erdos787Analytic.Sub186Alt1Init.init160_threshold_weak186",
        "Erdos787Analytic.Sub186Alt1Init.weak_of_alt1_186",
    ],
    "analytic/Erdos787Analytic/Sub193FloorLen.lean": [
        "Erdos787Analytic.Sub193FloorLen.hp1_193_of_diam_le",
        "Erdos787Analytic.Sub193FloorLen.floor_le_N_of_produced193",
    ],
    "analytic/Erdos787Analytic/Sub185AvgPerIndex.lean": [
        "Erdos787Analytic.Sub185AvgPerIndex.not_avgPerIndex180_185",
        "Erdos787Analytic.Sub185AvgPerIndex.gram185_of_auditSigma185",
        "Erdos787Analytic.Sub185AvgPerIndex.avgPerIndex185_of_auditSigma185",
    ],
    "analytic/Erdos787Analytic/Sub195Compose.lean": [
        "Erdos787Analytic.Sub195Compose.scaled_transfer_produced195",
    ],
    "analytic/Erdos787Analytic/Sub194HrepP1prod.lean": [
        "Erdos787Analytic.Sub194HrepP1prod.false_of_produced194",
        "Erdos787Analytic.Sub194HrepP1prod.hP1prod194",
        "Erdos787Analytic.Sub194HrepP1prod.hRepprod194",
    ],
    "analytic/Erdos787Analytic/Sub199Audit184.lean": [
        "Erdos787Analytic.Sub199Audit184.false_of_prefix_threshold_ssv199",
        "Erdos787Analytic.Sub199Audit184.mr_ge_of_package199",
    ],
    "analytic/Erdos787Analytic/Sub200Close.lean": [
        "Erdos787Analytic.Sub200Close.scaled_transfer_closed200",
        "Erdos787Analytic.Sub200Close.exists_X0_scaled_transfer_closed200",
        "Erdos787Analytic.Sub200Close.hx61_of_exp4000_le200",
    ],
    "analytic/Erdos787Analytic/Sub201FinalG.lean": [
        "Erdos787Analytic.Sub201FinalG.final_lower_bound201",
        "Erdos787Analytic.Sub201FinalG.final_lower_bound201_explicit",
        "Erdos787Analytic.Sub201FinalG.exists_large_sumFree201_explicit",
    ],
    "analytic/Erdos787Analytic/Sub196InitCases.lean": [
        "Erdos787Analytic.Sub196InitCases.hp1_prime169_from_first_or_weak196",
        "Erdos787Analytic.Sub196InitCases.init160_disjunction196",
    ],
    "analytic/Erdos787Analytic/Sub198BonferroniSigma.lean": [
        "Erdos787Analytic.Sub198BonferroniSigma.avgLastStep198_of_monoBudget",
        "Erdos787Analytic.Sub198BonferroniSigma.star4_obstruction198",
        "Erdos787Analytic.Sub198BonferroniSigma.star_abs_le198",
    ],
    "analytic/Erdos787Analytic/Sub203HostPrefix.lean": [
        "Erdos787Analytic.Sub203HostPrefix.hostPrefixFamily203_hostZ203",
        "Erdos787Analytic.Sub203HostPrefix.exists_thresholdData203_of_Mr_lt",
    ],
    "analytic/Erdos787Analytic/Sub205Gdef.lean": [
        "Sub205Gdef.le_g787_of_forall",
        "Sub205Gdef.le_g787Real_of_forall_int_of_proj",
        "Sub205Gdef.g787_le_of_card_eq",
    ],
    "analytic/Erdos787Analytic/Sub206RationalProj.lean": [
        "Sub206RationalProj.exists_int_host_uncond206",
        "Sub206RationalProj.bound_le_hostMaxReal_uncond206",
        "Sub206RationalProj.existsRationalFunctional206_of_positive",
    ],
    "analytic/Erdos787Analytic/Sub204HostContra.lean": [
        "Erdos787Analytic.Sub204HostContra.nearAmbient203_204",
        "Erdos787Analytic.Sub204HostContra.geomA204_card_le_mr",
    ],
    "analytic/Erdos787Analytic/Sub208NearAmbient.lean": [
        "Erdos787Analytic.Sub208NearAmbient.nearAmbient208",
    ],
    "analytic/Erdos787Analytic/Sub210HrepProd.lean": [
        "Erdos787Analytic.Sub210HRepProd.hRepProd210",
        "Erdos787Analytic.Sub210HRepProd.hp1_extSet_of_floor210",
    ],
    "analytic/Erdos787Analytic/Sub209Hp1Prod.lean": [
        "Erdos787Analytic.Sub209Hp1Prod.hp1_prod209",
    ],
    "analytic/Erdos787Analytic/Sub211Hp1Subsets.lean": [
        "Erdos787Analytic.Sub211Hp1Subsets.not_hp1ForSubsets210_one",
        "Erdos787Analytic.Sub211Hp1Subsets.hRepProd211",
    ],
    "analytic/Erdos787Analytic/Sub212HrepDown.lean": [
        "Erdos787Analytic.Sub212HRepDown.nearAmbient212",
        "Erdos787Analytic.Sub212HRepDown.avgRep212_of_midAvgExtRep44_212",
    ],
    "analytic/Erdos787Analytic/Sub213AvgRep.lean": [
        "Erdos787Analytic.Sub213AvgRep.avgRep212_iff_offDiagAvg213",
        "Erdos787Analytic.Sub213AvgRep.not_monoBudget198_constZ5_213",
        "Erdos787Analytic.Sub213AvgRep.extSet38_eq_fiber163_const213",
    ],
    "analytic/Erdos787Analytic/Sub214OffDiag.lean": [
        "Erdos787Analytic.Sub214OffDiag.exists_injective_of_avgPair_upto214",
        "Erdos787Analytic.Sub214OffDiag.sum_goodExtensions_ge_of_avgPair_level214",
    ],
    "analytic/Erdos787Analytic/Sub215FourierPair.lean": [
        "Erdos787Analytic.Sub215FourierPair.avgPair_levels_of_changMain215",
        "Erdos787Analytic.Sub215FourierPair.exists_chang215",
        "Erdos787Analytic.Sub215FourierPair.density_of_produced215",
    ],
    "analytic/Erdos787Analytic/Sub216L2Pair.lean": [
        "Erdos787Analytic.Sub216L2Pair.offDiagPair_levels_of_tailGain_signed216",
        "Erdos787Analytic.Sub216L2Pair.avgPair_level_of_rem216",
    ],
    "analytic/Erdos787Analytic/Sub217TailGain.lean": [
        "Erdos787Analytic.Sub217TailGain.tailGain217_of_modelSq217_at_produced",
        "Erdos787Analytic.Sub217TailGain.not_crude_numeric217",
    ],
    "analytic/Erdos787Analytic/Sub218SignedMain.lean": [
        "Erdos787Analytic.Sub218SignedMain.offDiagPair_levels_of_tripleTau_tailGain218",
        "Erdos787Analytic.Sub218SignedMain.tripleTau218_of_signedMain218",
    ],
    "analytic/Erdos787Analytic/Sub219ModelSq.lean": [
        "Erdos787Analytic.Sub219ModelSq.tailGain217_at_produced219",
        "Erdos787Analytic.Sub219ModelSq.exists_D_sumSqB219",
    ],
    "analytic/Erdos787Analytic/Sub220TripleTau.lean": [
        "Erdos787Analytic.Sub220TripleTau.offDiagPair_levels_of_avgPairEighth220",
    ],
    "analytic/Erdos787Analytic/Sub222TripleTau219.lean": [
        "Erdos787Analytic.Sub222TripleTau219.offDiagPair_levels_of_tripleTau219_tailGain217219",
    ],
    "analytic/Erdos787Analytic/Sub221PerFibre.lean": [
        "Erdos787Analytic.Sub221PerFibre.not_triplePerFibre_of_Kge221",
        "Erdos787Analytic.Sub221PerFibre.perFibre_of_hitCount_ge221",
    ],
    "analytic/Erdos787Analytic/Sub223AvgPairEighth.lean": [
        "Erdos787Analytic.Sub223AvgPairEighth.avgPairEighth220_of_sum_pair_ge223",
        "Erdos787Analytic.Sub223AvgPairEighth.sum_pair_univ223",
    ],
    "analytic/Erdos787Analytic/Sub224CloseAvg.lean": [
        "Erdos787Analytic.Sub224CloseAvg.avgPairEighth220_of_Q1_ge224",
        "Erdos787Analytic.Sub224CloseAvg.hHyp223_r1_of_large_tau224",
    ],
    "analytic/Erdos787Analytic/Sub225Q1Clique.lean": [
        "Erdos787Analytic.Sub225Q1Clique.produced_Q1_ge_of_coset225",
        "Erdos787Analytic.Sub225Q1Clique.avgPairEighth_level_of_Q2_ge225",
    ],
    "analytic/Erdos787Analytic/Sub226CosetClique.lean": [
        "Erdos787Analytic.Sub226CosetClique.triple_ge_coset225",
        "Erdos787Analytic.Sub226CosetClique.avgPairEighth_level_of_Q3_ge225",
    ],
    "analytic/Erdos787Analytic/Sub227ProducedScale.lean": [
        "Erdos787Analytic.Sub227ProducedScale.produced_Q1_ge_of_hCoset219227",
        "Erdos787Analytic.Sub227ProducedScale.triple_ge_abstract227",
    ],
    "analytic/Erdos787Analytic/Sub228CosetIneq.lean": [
        "Sub228CosetIneq.pure_false228",
        "Sub228CosetIneq.cube_divide_card_sq_le_triple228",
    ],
    "analytic/Erdos787Analytic/Sub229KMExtract.lean": [
        "Erdos787Analytic.Sub229Km.km_feeds_hp1_prod229",
    ],
    "analytic/Erdos787Analytic/Sub230KMHp1.lean": [
        "Erdos787Analytic.Sub230KMHp1.hp1_prod209_km",
    ],
    "analytic/Erdos787Analytic/Sub231WeakFibre.lean": [
        "Erdos787Analytic.Sub231WeakFibre.offDiagPair_levels_of_avgPairWeak231",
        "Erdos787Analytic.Sub231WeakFibre.avgPairWeak_of_cliqueMass231",
    ],
    "analytic/Erdos787Analytic/Sub232TernaryExcl.lean": [
        "Sub232TernaryExcl.NT232_not_thresholdData232",
        "Sub232TernaryExcl.NT232_stageBlock232",
    ],
    "analytic/Erdos787Analytic/Sub233Assembly.lean": [
        "Erdos787Analytic.Sub233Assembly.g787_lower_bound233",
        "Erdos787Analytic.Sub233Assembly.g787Real_lower_bound233",
    ],
    "analytic/Erdos787Analytic/Sub234CliqueSq.lean": [
        "Erdos787Analytic.Sub234CliqueSq.avgPairWeak234_produced_of_cliqueSq",
        "Erdos787Analytic.Sub234CliqueSq.midRep_ge_KM234",
    ],
    "analytic/Erdos787Analytic/Sub235CliqueKM.lean": [
        "Erdos787Analytic.Sub235CliqueKM.avgPairWeak235_produced_of_HF_HNum",
        "Erdos787Analytic.Sub235CliqueKM.midRep_ge_KM235",
    ],
    "analytic/Erdos787Analytic/Sub237HFNum.lean": [
        "Erdos787Analytic.Sub237HFNum.avgPairWeak_level1_hybrid237",
        "Erdos787Analytic.Sub237HFNum.Scale236_produced_of_big237",
    ],
    "analytic/Erdos787Analytic/Sub238HF235.lean": [
        "Erdos787Analytic.Sub238HF235.avgPairWeak238_produced_of_HFKM_Scale",
        "Erdos787Analytic.Sub238HF235.HF235_of_cum238",
    ],
    "analytic/Erdos787Analytic/Sub239CumRatio.lean": [
        "Erdos787Analytic.Sub239CumRatio.avgPairWeak239_produced_of_RatioStep",
        "Erdos787Analytic.Sub239CumRatio.G_sq_le239",
    ],
    "analytic/Erdos787Analytic/Sub241KMFormal.lean": [
        "Erdos787Analytic.Sub241KMFormal.hp1_km241",
        "Erdos787Analytic.Sub241KMFormal.hp1_prod209_of_km_or_init241",
    ],
    "analytic/Erdos787Analytic/Sub242InitFirst.lean": [
        "Erdos787Analytic.Sub242InitFirst.hp1_prime169_of_traceAlt242",
        "Erdos787Analytic.Sub242InitFirst.hp1_of_trace_weak242",
    ],
    "analytic/Erdos787Analytic/Sub240RatioStep.lean": [
        "Erdos787Analytic.Sub240RatioStep.HF235_produced_of_TraceAlt_Ratio240",
        "Erdos787Analytic.Sub240RatioStep.pair0_ge_hp1_240",
    ],
    "analytic/Erdos787Analytic/Sub241bRatioKM.lean": [
        "Erdos787Analytic.Sub241bRatioKM.HF235_produced_of_PairStep241b",
        "Erdos787Analytic.Sub241bRatioKM.RatioStep_of_B_le_card241b",
    ],
    "analytic/Erdos787Analytic/Sub244KMAudit.lean": [
        "Erdos787Analytic.Sub244KMAudit.hp1_prod209_of_TraceAlt244",
        "Erdos787Analytic.Sub244KMAudit.pair0_ge_hp1_244",
    ],
    "analytic/Erdos787Analytic/Sub243TraceAlt.lean": [
        "Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_checks243",
        "Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_card_le_101",
    ],
    "analytic/Erdos787Analytic/Sub241cPairstep.lean": [
        "Erdos787Analytic.Sub241cPairstep.sum_card_inter_le_Fmass_succ241c",
        "Erdos787Analytic.Sub241cPairstep.univ_diag_insufficient241c",
    ],
    "analytic/Erdos787Analytic/Sub245Dense.lean": [
        "Erdos787Analytic.Sub245Dense.traceAlt242_iff_first245",
        "Erdos787Analytic.Sub245Dense.first_of_trace245",
    ],
    "analytic/Erdos787Analytic/Sub248AssemblyTA.lean": [
        "Erdos787Analytic.Sub248AssemblyTA.g787_lower_boundTA248",
        "Erdos787Analytic.Sub248AssemblyTA.g787Real_lower_boundTA248",
    ],
    "analytic/Erdos787Analytic/Sub246DenseWeak.lean": [
        "Erdos787Analytic.Sub246DenseWeak.not_forall_dense_weak246",
        "Erdos787Analytic.Sub246DenseWeak.not_hBge_empty246",
    ],
    "analytic/Erdos787Analytic/Sub247Pairstep.lean": [
        "Erdos787Analytic.Sub247Pairstep.HF235_produced_of_gap247",
        "Erdos787Analytic.Sub247Pairstep.hBig237_of_firstMoment247",
    ],
    "analytic/Erdos787Analytic/Sub249ReachDense.lean": [
        "Erdos787Analytic.Sub249ReachDense.weak_dense_of_reach_equidist249",
        "Erdos787Analytic.Sub249ReachDense.P40_B_ge249",
    ],
    "analytic/Erdos787Analytic/Sub250GapFibre.lean": [
        "Erdos787Analytic.Sub250GapFibre.WeightedFibreBound233_of_250inputs",
        "Erdos787Analytic.Sub250GapFibre.FirstMoment247_of_equid250",
    ],
    "analytic/Erdos787Analytic/Sub251SummedEquid.lean": [
        "Erdos787Analytic.Sub251SummEquid.summed_P40_ge251",
        "Erdos787Analytic.Sub251SummEquid.weak_of_summed251",
    ],
    "analytic/Erdos787Analytic/Sub252MainTerm.lean": [
        "Erdos787Analytic.Sub252MainTerm.MainTerm_and_FibrePair_produced252",
        "Erdos787Analytic.Sub252MainTerm.uniform_doubling_false252",
    ],
    "analytic/Erdos787Analytic/Sub253UniformHno.lean": [
        "Erdos787Analytic.Sub253UniformHno.yPair_lower253",
        "Erdos787Analytic.Sub253UniformHno.yPair_not_intPair253",
        "Erdos787Analytic.Sub253UniformHno.UniformInt253_produced_of_yTransfer",
        "Erdos787Analytic.Sub253UniformHno.produced253_of_yTransfer",
    ],
    "analytic/Erdos787Analytic/Sub254SummedIntMid.lean": [
        "Erdos787Analytic.Sub254SummedIntMid.summedIntMid_of_diag254",
        "Erdos787Analytic.Sub254SummedIntMid.summedIntMid_of_single_interval254",
        "Erdos787Analytic.Sub254SummedIntMid.summedIntMid_of_classC254",
        "Erdos787Analytic.Sub254SummedIntMid.sub92_insufficient254",
    ],
    "analytic/Erdos787Analytic/Sub255FibreUniform.lean": [
        "Erdos787Analytic.Sub255FibreUniform.fibreUniform_supplies_hp1_and_avg",
        "Erdos787Analytic.Sub255FibreUniform.countingInput_of_produced_fibreUniform",
    ],
    "analytic/Erdos787Analytic/Sub256GreedyStep.lean": [
        "Erdos787Analytic.Sub256GreedyStep.exists_midNeigh_ge255",
        "Erdos787Analytic.Sub256GreedyStep.strengthened_hno255",
        "Erdos787Analytic.Sub256GreedyStep.add_notMem_host_of_stage255",
    ],
    "analytic/Erdos787Analytic/Sub257FibreBudget.lean": [
        "Erdos787Analytic.Sub257FibreBudget.km_budget_fail_rge1_256",
        "Erdos787Analytic.Sub257FibreBudget.e162_budget_fail_256",
    ],
    "analytic/Erdos787Analytic/Sub258KmBlock.lean": [
        "Erdos787Analytic.Sub258KmBlock.exists_sift_median256",
        "Erdos787Analytic.Sub258KmBlock.exists_sift_median_cross256",
    ],
    "analytic/Erdos787Analytic/Sub259PerFibreIter162.lean": [
        "Erdos787Analytic.Sub259PerFibreIter162.diag_fibre256",
        "Erdos787Analytic.Sub259PerFibreIter162.hp1Ey_implies_fibre256",
        "Erdos787Analytic.Sub259PerFibreIter162.E162_gt_363kf_of_le_le256",
    ],
    "analytic/Erdos787Analytic/Sub260CarryLP.lean": [
        "Erdos787Analytic.Sub260CarryLP.card_sq_div_pow16_le_sum_P40_class256",
        "Erdos787Analytic.Sub260CarryLP.summedIntMid_of_single_interval256",
    ],
    "analytic/Erdos787Analytic/Sub261GapFibreFix.lean": [
        "Erdos787Analytic.Sub261GapFibreFix.avgPairWeak256_of_perLevel",
        "Erdos787Analytic.Sub261GapFibreFix.produced256_of_yTransfer",
        "Erdos787Analytic.Sub261GapFibreFix.not_hlogJ256_lamGap253",
    ],
    "analytic/Erdos787Analytic/Sub262AssemblyB.lean": [
        "Erdos787Analytic.Sub262AssemblyB.g787_lower_boundB257",
        "Erdos787Analytic.Sub262AssemblyB.g787Real_lower_boundB257",
    ],
    "analytic/Erdos787Analytic/Sub263SignedMain.lean": [
        "Erdos787Analytic.Sub263SignedMain.avgPairWeak231_of_signedMainInput257_at_produced",
    ],
    "analytic/Erdos787Analytic/Sub264MainTermBudget.lean": [
        "Erdos787Analytic.Sub264MainTermBudget.norm_errPart_out_le_halfMain_257",
        "Erdos787Analytic.Sub264MainTermBudget.avgPairWeak_level_of_total_half_err_257",
        "Erdos787Analytic.Sub264MainTermBudget.split_diag_obstruction_257",
    ],
    "analytic/Erdos787Analytic/Sub265YTransferBlocks.lean": [
        "Erdos787Analytic.Sub265YTransferBlocks.blockwise_counterexample257",
        "Erdos787Analytic.Sub265YTransferBlocks.not_YTransfer257",
    ],
    "analytic/Erdos787Analytic/Sub266KmSpectral.lean": [
        "Erdos787Analytic.Sub266KmSpectral.exists_sift_median_gen258",
        "Erdos787Analytic.Sub266KmSpectral.exists_sift_median_cross_gen258",
    ],
    "analytic/Erdos787Analytic/Sub267YTransferEnergy.lean": [
        "Erdos787Analytic.Sub267YTransferEnergy.R1_sq_le_energy258",
        "Erdos787Analytic.Sub267YTransferEnergy.energy_lower_doubling258",
    ],
    "analytic/Erdos787Analytic/Sub268UniformParity.lean": [
        "Erdos787Analytic.Sub268UniformParity.card_sq_le_classes_mul_intPairCount258",
        "Erdos787Analytic.Sub268UniformParity.sq_card_le_two_mul_intPairCount_of_interval258",
    ],
    "analytic/Erdos787Analytic/Sub269ResidualModel.lean": [
        "Erdos787Analytic.Sub269ResidualModel.false_of_card_lt258",
        "Erdos787Analytic.Sub269ResidualModel.pairSet_image_le_midPairCount258",
    ],
    "analytic/Erdos787Analytic/Sub270Km44.lean": [
        "Erdos787Analytic.Sub270Km44.lemma44_density259",
        "Erdos787Analytic.Sub270Km44.weighted_pigeonhole_subset259",
    ],
    "analytic/Erdos787Analytic/Sub271SignedMainRec.lean": [
        "Erdos787Analytic.Sub271SignedMainRec.crossUniv259_succ259_exact259",
        "Erdos787Analytic.Sub271SignedMainRec.norm_crossUniv_normalized259",
    ],
    "analytic/Erdos787Analytic/Sub272SandersAudit.lean": [
        "Erdos787Analytic.Sub272SandersAudit.uniform_of_gap_model259",
        "Erdos787Analytic.Sub272SandersAudit.fibreUniform_of_gap_model259",
    ],
    "analytic/Erdos787Analytic/Sub273Retention.lean": [
        "Erdos787Analytic.Sub273Retention.summedIntMid_of_uniform259",
        "Erdos787Analytic.Sub273Retention.sum_P40_B_eq_sum_sq_ref259",
    ],
    "analytic/Erdos787Analytic/Sub274BogolyubovGap.lean": [
        "Erdos787Analytic.Sub274BogolyubovGap.uniform_of_bohr_cover260",
        "Erdos787Analytic.Sub274BogolyubovGap.fibreUniform_of_bohr_cover260",
    ],
    "analytic/Erdos787Analytic/Sub275InitMaxEquid.lean": [
        "Erdos787Analytic.Sub275InitMaxEquid.maximality_empty_class260",
        "Erdos787Analytic.Sub275InitMaxEquid.no_uniform_d1_beta_three_quarters260",
    ],
    "analytic/Erdos787Analytic/Sub276Km5.lean": [
        "Erdos787Analytic.Sub276Km5.prop51_even260",
        "Erdos787Analytic.Sub276Km5.decoupling_norm260",
    ],
    "analytic/Erdos787Analytic/Sub277FibreEquid.lean": [
        "Erdos787Analytic.Sub277FibreEquid.fibreUniform_of_fibreEquid260",
        "Erdos787Analytic.Sub277FibreEquid.not_fibreEquid260",
    ],
    "analytic/Erdos787Analytic/Sub278Km45.lean": [
        "Erdos787Analytic.Sub278Km45.cor45_paper260",
        "Erdos787Analytic.Sub278Km45.cor45_robust260",
    ],
    "analytic/Erdos787Analytic/Sub279Km54.lean": [
        "Erdos787Analytic.Sub279Km54.prop54_mul261",
        "Erdos787Analytic.Sub279Km54.cor56_all261",
    ],
    "analytic/Erdos787Analytic/Sub280Km47.lean": [
        "Erdos787Analytic.Sub280Km47.lemma47_counting261",
        "Erdos787Analytic.Sub280Km47.lemma49_density261",
    ],
    "analytic/Erdos787Analytic/Sub281Km6.lean": [
        "Erdos787Analytic.Sub281Km6.exists_localDensity_ge261",
        "Erdos787Analytic.Sub281Km6.midCount_image_le261",
    ],
    "analytic/Erdos787Analytic/Sub282Km58.lean": [
        "Erdos787Analytic.Sub282Km58.lemma58_local_decoupling261",
        "Erdos787Analytic.Sub282Km58.lemma59_local_lower261",
    ],
    "analytic/Erdos787Analytic/Sub283Z0Max.lean": [
        "Erdos787Analytic.Sub283Z0Max.cubic_average_identity261",
        "Erdos787Analytic.Sub283Z0Max.summedIntMid_of_cubic_max261",
    ],
    "analytic/Erdos787Analytic/Sub284Km411.lean": [
        "Erdos787Analytic.Sub284Km411.lemma411_density262",
        "Erdos787Analytic.Sub284Km411.cor413_local_witness262",
    ],
    "analytic/Erdos787Analytic/Sub285Km7.lean": [
        "Erdos787Analytic.Sub285Km7.prop717_safe262",
        "Erdos787Analytic.Sub285Km7.cor710_of_isRegular262",
    ],
    "analytic/Erdos787Analytic/Sub286BogSharp.lean": [
        "Erdos787Analytic.Sub286BogSharp.bogolyubov_sharp_quarter262",
        "Erdos787Analytic.Sub286BogSharp.domination_fails262",
    ],
    "analytic/Erdos787Analytic/Sub287Km85.lean": [
        "Erdos787Analytic.Sub287Km85.exists_km85_bohr262",
    ],
    "analytic/Erdos787Analytic/Sub288Km8.lean": [
        "Erdos787Analytic.Sub288Km8.lemma84_of_inputs262",
        "Erdos787Analytic.Sub288Km8.prop89_transport262",
    ],
    "analytic/Erdos787Analytic/Sub289Km77.lean": [
        "Erdos787Analytic.Sub289Km77.prodDirichlet_succ263",
        "Erdos787Analytic.Sub289Km77.prop77_of_prodDirichlet263",
    ],
    "analytic/Erdos787Analytic/Sub290Km710.lean": [
        "Erdos787Analytic.Sub290Km710.exists_km_hsize_dilate263",
        "Erdos787Analytic.Sub290Km710.cor710_kmForm263",
    ],
    "analytic/Erdos787Analytic/Sub291Km89Stage.lean": [
        "Erdos787Analytic.Sub291Km89Stage.stage1_and_stage2_of_isRegular263",
        "Erdos787Analytic.Sub291Km89Stage.lemma84_of_stage12_263",
    ],
    "analytic/Erdos787Analytic/Sub292Km85Dyadic.lean": [
        "Erdos787Analytic.Sub292Km85Dyadic.exists_km85_budget_fixed263",
    ],
    "analytic/Erdos787Analytic/Sub293SandersIter.lean": [
        "Erdos787Analytic.Sub293SandersIter.sanders_dichotomy263",
    ],
    "analytic/Erdos787Analytic/Sub294Km810.lean": [
        "Erdos787Analytic.Sub294Km810.exists_terminal810",
        "Erdos787Analytic.Sub294Km810.size_bound_paper810",
    ],
    "analytic/Erdos787Analytic/Sub295Km89Avg.lean": [
        "Erdos787Analytic.Sub295Km89Avg.havg_of_niceness34_264",
    ],
    "analytic/Erdos787Analytic/Sub296SandersRel.lean": [
        "Erdos787Analytic.Sub296SandersRel.two_pow_le_K_rel264",
    ],
    "analytic/Erdos787Analytic/Sub297OneStep.lean": [
        "Erdos787Analytic.Sub297OneStep.prop77_of_succMin264",
    ],
    "analytic/Erdos787Analytic/Sub298CrootSisask.lean": [
        "Erdos787Analytic.Sub298CrootSisask.exists_km85_of_ss51_output264",
    ],
    "analytic/Erdos787Analytic/Sub299Ss51.lean": [
        "Erdos787Analytic.Sub299Ss51.ss51Output264_of_L2Sampling265",
    ],
    "analytic/Erdos787Analytic/Sub300RelTransfer.lean": [
        "Erdos787Analytic.Sub300RelTransfer.relTransfer264_of_fibre265",
    ],
    "analytic/Erdos787Analytic/Sub301Ex73.lean": [
        "Erdos787Analytic.Sub301Ex73.havg_of_niceness34_shrunk265",
        "Erdos787Analytic.Sub301Ex73.exists_regular_bohr_sandwich265",
    ],
    "analytic/Erdos787Analytic/Sub302KmAssembly.lean": [
        "Erdos787Analytic.Sub302KmAssembly.kmInput230_of_inputs265",
    ],
    "analytic/Erdos787Analytic/Sub303SuccMin.lean": [
        "Erdos787Analytic.Sub303SuccMin.exists_succMinData264weak265",
    ],
    "analytic/Erdos787Analytic/Sub304Ex73Exact.lean": [
        "Erdos787Analytic.Sub304Ex73Exact.exists_regular_bohr_eq_doubledCube_shrunk266",
    ],
    "analytic/Erdos787Analytic/Sub305L2Sampling.lean": [
        "Erdos787Analytic.Sub305L2Sampling.l2Sampling266_corrected_budget266",
        "Erdos787Analytic.Sub305L2Sampling.not_l2Sampling265_product_counterexample266",
    ],
    "analytic/Erdos787Analytic/Sub306FibreLemma.lean": [
        "Erdos787Analytic.Sub306FibreLemma.not_fibreConditionalMeanLemma265",
    ],
    "analytic/Erdos787Analytic/Sub307Prop810.lean": [
        "Erdos787Analytic.Sub307Prop810.prop810810",
    ],
    "analytic/Erdos787Analytic/Sub308Mink2.lean": [
        "Erdos787Analytic.Sub308Mink2.exists_succMinData264C266",
    ],
    "analytic/Erdos787Analytic/Sub309PrimeSupply.lean": [
        "Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_threshold",
    ],
    "analytic/Erdos787Analytic/Sub310FibreLemma2.lean": [
        "Erdos787Analytic.Sub310FibreLemma2.fibreConditionalMeanLemma267_proved",
    ],
    "analytic/Erdos787Analytic/Sub311SsP.lean": [
        "Erdos787Analytic.Sub311SsP.ssSampling267",
    ],
    "analytic/Erdos787Analytic/Sub312Bridges.lean": [
        "Erdos787Analytic.Sub312Bridges.nextPack267",
        "Erdos787Analytic.Sub312Bridges.stage3_prog267",
    ],
    "analytic/Erdos787Analytic/Sub313B2.lean": [
        "Erdos787Analytic.Sub313B2.hProp810'_of_explicit",
    ],
    "analytic/Erdos787Analytic/Sub314Iiiv.lean": [
        "Erdos787Analytic.Sub314Iiiv.spanMass_ge268",
    ],
    "analytic/Erdos787Analytic/Sub315SmoothAlign.lean": [
        "Erdos787Analytic.Sub315SmoothAlign.smoothing810_268",
        "Erdos787Analytic.Sub315SmoothAlign.prop810810268_discharged",
    ],
    "analytic/Erdos787Analytic/Sub316B3.lean": [
        "Erdos787Analytic.Sub316B3.stage3_core268",
    ],
    "analytic/Erdos787Analytic/Sub317Sampling.lean": [
        "Erdos787Analytic.Sub317Sampling.lpSampling267_proved268",
    ],
    "analytic/Erdos787Analytic/Sub318Ss51Forall.lean": [
        "Erdos787Analytic.Sub318Ss51Forall.hB1ss51_of_ss51_unconditional",
    ],
    "analytic/Erdos787Analytic/Sub319SuccMinC.lean": [
        "Erdos787Analytic.Sub319SuccMinC.prop77Field4π269",
    ],
    "analytic/Erdos787Analytic/Sub320M1a.lean": [
        "Erdos787Analytic.Sub320M1a.stage3_translate_of_h85_16",
    ],
    "analytic/Erdos787Analytic/Sub321M45.lean": [
        "Erdos787Analytic.Sub321M45.doubling_bohr_factor_two269",
    ],
    "analytic/Erdos787Analytic/Sub322KmRecord2.lean": [
        "Erdos787Analytic.Sub322KmRecord2.kmInput230_of_inputs269",
    ],
    "analytic/Erdos787Analytic/Sub323H77Weak.lean": [
        "Erdos787Analytic.Sub323H77Weak.prop77Field4π810_proved",
    ],
    "analytic/Erdos787Analytic/Sub324PrimeSmall.lean": [
        "Erdos787Analytic.Sub324PrimeSmall.hPrimeSupply270_of_309",
    ],
    "analytic/Erdos787Analytic/Sub325Iiiv2.lean": [
        "Erdos787Analytic.Sub325Iiiv2.weighted_ge270",
    ],
    "analytic/Erdos787Analytic/Sub326DblEta.lean": [
        "Erdos787Analytic.Sub326DblEta.hB1ss51_discharge269",
    ],
    "analytic/Erdos787Analytic/Sub327Rank1.lean": [
        "Erdos787Analytic.Sub327Rank1.hRank1Needed269_false",
    ],
    "analytic/Erdos787Analytic/Sub328Prop810Exp.lean": [
        "Erdos787Analytic.Sub328Prop810Exp.prop810810_explicit271_at512",
    ],
    "analytic/Erdos787Analytic/Sub329Rank1Fix.lean": [
        "Erdos787Analytic.Sub329Rank1Fix.hRank1Needed271_of_roth271",
    ],
    "analytic/Erdos787Analytic/Sub330M1aResid.lean": [
        "Erdos787Analytic.Sub330M1aResid.m1a_closed271",
    ],
    "analytic/Erdos787Analytic/Sub331Prop810V3.lean": [
        "Erdos787Analytic.Sub331Prop810V3.hProp810_v3",
    ],
    "analytic/Erdos787Analytic/Sub332Iiiw.lean": [
        "Erdos787Analytic.Sub332Iiiw.iiiW270_proved",
    ],
    "analytic/Erdos787Analytic/Sub333Rank1Succ.lean": [
        "Erdos787Analytic.Sub333Rank1Succ.hRank1Needed272",
    ],
    "analytic/Erdos787Analytic/Sub334IiivFix.lean": [
        "Erdos787Analytic.Sub334IiivFix.iiiV270_proved_c0",
    ],
    "analytic/Erdos787Analytic/Sub335Exponent.lean": [
        "Erdos787Analytic.Sub335Exponent.final_arith271_strong12",
    ],
    "analytic/Erdos787Analytic/Sub336Capstone.lean": [
        "Erdos787Analytic.Sub336Capstone.kmInput230_of_inputs270",
    ],
    "analytic/Erdos787Analytic/Sub337PrimeEff.lean": [
        "Erdos787Analytic.Sub337PrimeEff.exists_primeSupply810_threshold_explicit272",
    ],
    "analytic/Erdos787Analytic/Sub338PrimeStrong.lean": [
        "Erdos787Analytic.Sub338PrimeStrong.log_T271Strong273_le273",
    ],
    "analytic/Erdos787Analytic/Sub339H77Field.lean": [
        "Erdos787Analytic.Sub339H77Field.hProp77C269_proved273",
    ],
    "analytic/Erdos787Analytic/Sub340Rank1High.lean": [
        "Erdos787Analytic.Sub340Rank1High.hRank1High273",
    ],
    "analytic/Erdos787Analytic/Sub341D12.lean": [
        "Erdos787Analytic.Sub341D12.kmExponent12_272",
    ],
    "analytic/Erdos787Analytic/Sub342Capstone2.lean": [
        "Erdos787Analytic.Sub342Capstone2.kmInput230le_unconditional272",
    ],
    "analytic/Erdos787Analytic/Sub343D12Uncond.lean": [
        "Erdos787Analytic.Sub343D12Uncond.kmExponent12_uncond274",
    ],
    "analytic/Erdos787Analytic/Sub344EtaFit.lean": [
        "Erdos787Analytic.Sub344EtaFit.budget_fit274",
    ],
    "analytic/Erdos787Analytic/Sub345Rank1Realize.lean": [
        "Erdos787Analytic.Sub345Rank1Realize.rank1RealizePack274_proved",
    ],
    "analytic/Erdos787Analytic/Sub346Width.lean": [
        "Erdos787Analytic.Sub346Width.exists_regular_bohr_eq_shrunkAdjusted274",
    ],
    "analytic/Erdos787Analytic/Sub347Red810.lean": [
        "Erdos787Analytic.Sub347Red810.reduced810Form272_variant",
    ],
    "analytic/Erdos787Analytic/Sub348Red273.lean": [
        "Erdos787Analytic.Sub348Red273.hRed273_of_variant",
    ],
    "analytic/Erdos787Analytic/Sub349Ex73Adj.lean": [
        "Erdos787Analytic.Sub349Ex73Adj.hEx73_273_discharge_full275",
    ],
    "analytic/Erdos787Analytic/Sub350DblEta.lean": [
        "Erdos787Analytic.Sub350DblEta.hDblEta270_discharge275_repaired",
    ],
    "analytic/Erdos787Analytic/Sub351Rank1Form.lean": [
        "Erdos787Analytic.Sub351Rank1Form.hRank1Form275",
    ],
    "analytic/Erdos787Analytic/Sub352Capstone3.lean": [
        "Erdos787Analytic.Sub352Capstone3.kmInput230le_unconditional275",
    ],
    "analytic/Erdos787Analytic/Sub353Capstone5.lean": [
        "Erdos787Analytic.Sub353Capstone5.kmInput230le_unconditional275",
    ],
    "analytic/Erdos787Analytic/Sub354Capstone4.lean": [
        "Erdos787Analytic.Sub354Capstone4.kmInput230le_unconditional275",
    ],
    "analytic/Erdos787Analytic/Sub355DblEta2.lean": [
        "Erdos787Analytic.Sub355DblEta2.hDblEta270_discharge276_of_pair",
    ],
    "analytic/Erdos787Analytic/Sub356HlogInv.lean": [
        "Erdos787Analytic.Sub356HlogInv.hlog277_discharge",
    ],
    "analytic/Erdos787Analytic/Sub357RothInput.lean": [
        "Erdos787Analytic.Sub357RothInput.hRank1Needed276",
    ],
    "analytic/Erdos787Analytic/Sub358BohrUpper.lean": [
        "Erdos787Analytic.Sub358BohrUpper.bohr_card_le_div277",
    ],
    "analytic/Erdos787Analytic/Sub359Rank1Iter.lean": [
        "Erdos787Analytic.Sub359Rank1Iter.rank1_iter277",
    ],
    "analytic/Erdos787Analytic/Sub360RepairAdj.lean": [
        "Erdos787Analytic.Sub360RepairAdj.hRepairAdjusted275_discharge277",
    ],
    "analytic/Erdos787Analytic/Sub361Capstone6.lean": [
        "Erdos787Analytic.Sub361Capstone6.kmInput230le_unconditional277",
    ],
    "analytic/Erdos787Analytic/Sub365Audit.lean": [
        "Erdos787Analytic.Sub365Audit.no_KmInputs277",
    ],
    "analytic/Erdos787Analytic/Sub366Bridge.lean": [
        "Erdos787Analytic.Sub366Bridge.integer_bound",
    ],
    "analytic/Erdos787Analytic/Sub367Eta.lean": [
        "Erdos787Analytic.Sub367Eta.eta_fit_rank_cap",
    ],
    "analytic/Erdos787Analytic/Sub368RankSplit.lean": [
        "Erdos787Analytic.Sub368RankSplit.rank_one_split",
    ],
    "analytic/Erdos787Analytic/Sub369Rank2Red.lean": [
        "Erdos787Analytic.Sub369Rank2Red.rank1_via_rank2_279",
    ],
    "analytic/Erdos787Analytic/Sub370WeightedAt.lean": [
        "Erdos787Analytic.Sub370WeightedAt.weightedAt_of_signedMain279",
    ],
    "analytic/Erdos787Analytic/Sub371Stage2Preserved.lean": [
        "Erdos787Analytic.Sub371Stage2Preserved.eta_fit_preserved279",
    ],
    "analytic/Erdos787Analytic/Sub372RankCap.lean": [
        "Erdos787Analytic.Sub372RankCap.local279",
    ],
    "analytic/Erdos787Analytic/Sub373AuditRepair.lean": [
        "Erdos787Analytic.Sub373AuditRepair.not_hRepairAdjusted275",
    ],
    "analytic/Erdos787Analytic/Sub374Realize278.lean": [
        "Erdos787Analytic.Sub374Realize278.hRank1Realize278_discharge281",
    ],
    "analytic/Erdos787Analytic/Sub375Capstone8.lean": [
        "Erdos787Analytic.Sub375Capstone8.kmInput230le278",
    ],
    "analytic/Erdos787Analytic/Sub376RothDichotomy.lean": [
        "Erdos787Analytic.Sub376RothDichotomy.hRothInput278_discharge281",
    ],
    "analytic/Erdos787Analytic/Sub377DomInput.lean": [
        "Erdos787Analytic.Sub377DomInput.DomInput281_amended281",
    ],
    "analytic/Erdos787Analytic/Sub378Rank1Term.lean": [
        "Erdos787Analytic.Sub378Rank1Term.rank1_iter_terminal282",
    ],
    "analytic/Erdos787Analytic/Sub379Capstone9.lean": [
        "Erdos787Analytic.Sub379Capstone9.kmInput230le279",
    ],
    "analytic/Erdos787Analytic/Sub380Packaging.lean": [
        "Erdos787Analytic.Sub380Packaging.amended281",
    ],
    "analytic/Erdos787Analytic/Sub381DomConv.lean": [
        "Erdos787Analytic.Sub381DomConv.dom_conversion283_genuine",
    ],
    "analytic/Erdos787Analytic/Sub382SmallRoth.lean": [
        "Erdos787Analytic.Sub382SmallRoth.smallRoth279_discharge283",
    ],
    "analytic/Erdos787Analytic/Sub383Repair278.lean": [
        "Erdos787Analytic.Sub383Repair278.hRepair278_discharge283",
    ],
    "analytic/Erdos787Analytic/Sub384Hfit.lean": [
        "Erdos787Analytic.Sub384Hfit.hfit279_discharge283",
    ],
    "analytic/Erdos787Analytic/Sub385Capstone10.lean": [
        "Erdos787Analytic.Sub385Capstone10.kmInput230le279",
    ],
    "analytic/Erdos787Analytic/Sub386DomConv283.lean": [
        "Erdos787Analytic.Sub386DomConv283.hDomConv283_discharge284",
    ],
    "analytic/Erdos787Analytic/Sub387SmallRoth283.lean": [
        "Erdos787Analytic.Sub387SmallRoth283.hSmallRoth283_discharge284",
    ],
    "analytic/Erdos787Analytic/Sub388Repair283.lean": [
        "Erdos787Analytic.Sub388Repair283.hRepair283_discharge284",
    ],
    "analytic/Erdos787Analytic/Sub389Hfit283.lean": [
        "Erdos787Analytic.Sub389Hfit283.hfit283_discharge284",
    ],
    "analytic/Erdos787Analytic/Sub390Capstone11.lean": [
        "Erdos787Analytic.Sub390Capstone11.kmInput230le281",
    ],
    "analytic/Erdos787Analytic/Sub391DomPackaging.lean": [
        "Erdos787Analytic.Sub391DomPackaging.domPackaging283_discharge285",
    ],
    "analytic/Erdos787Analytic/Sub392Repair283.lean": [
        "Erdos787Analytic.Sub392Repair283.hRepair283_discharge285",
    ],
    "analytic/Erdos787Analytic/Sub393Hfit283.lean": [
        "Erdos787Analytic.Sub393Hfit283.hfit283_discharge285",
    ],
    "analytic/Erdos787Analytic/Sub394SmallRoth283.lean": [
        "Erdos787Analytic.Sub394SmallRoth283.hSmallRoth283_discharge285",
    ],
    "analytic/Erdos787Analytic/Sub395Capstone12.lean": [
        "Erdos787Analytic.Sub395Capstone12.kmInput230le282",
    ],
    "analytic/Erdos787Analytic/Sub396Repair283Full.lean": [
        "Erdos787Analytic.Sub396Repair283Full.hRepair283_discharge286",
    ],
    "analytic/Erdos787Analytic/Sub397SmallRoth283Full.lean": [
        "Erdos787Analytic.Sub397SmallRoth283Full.hSmallRoth283_discharge286",
    ],
    "analytic/Erdos787Analytic/Sub398DomPackaging285.lean": [
        "Erdos787Analytic.Sub398DomPackaging285.domPackaging286_discharge286",
    ],
    "analytic/Erdos787Analytic/Sub399Capstone13.lean": [
        "Erdos787Analytic.Sub399Capstone13.kmInput230le286",
    ],
    "analytic/Erdos787Analytic/Sub400Hfit283Full.lean": [
        "Erdos787Analytic.Sub400Hfit283Full.hfit283_discharge286",
    ],
    "analytic/Erdos787Analytic/Sub401Endpoint.lean": [
        "Erdos787Analytic.Sub401Endpoint.g787_of_KM_and_weighted287",
    ],
    "analytic/Erdos787Analytic/Sub402WeightedAt.lean": [
        "Erdos787Analytic.Sub402WeightedAt.eventual_weighted287",
    ],
    "analytic/Erdos787Analytic/Sub403Roth271.lean": [
        "Erdos787Analytic.Sub403Roth271.rothInput271_discharge287_uncond",
    ],
    "analytic/Erdos787Analytic/Sub404Adjusted403.lean": [
        "Erdos787Analytic.Sub404Adjusted403.exists_adjusted_with_floor",
    ],
    "analytic/Erdos787Analytic/Sub405Local403.lean": [
        "Erdos787Analytic.Sub405Local403.Local.density_increment",
        "Erdos787Analytic.Sub405Local403.Rho.no_legacy_record",
    ],
    "analytic/Erdos787Analytic/Sub406Step403.lean": [
        "Erdos787Analytic.Sub406Step403.reduced_step",
        "Erdos787Analytic.Sub406Step403.rank_one_step",
    ],
    "analytic/Erdos787Analytic/Sub407WeightedSub.lean": [
        "Erdos787Analytic.Sub407WeightedSub.weightedAt407_uncond",
    ],
    "analytic/Erdos787Analytic/Sub408Constants.lean": [
        "Erdos787Analytic.Sub408Constants.C407_pos407",
    ],
    "analytic/Erdos787Analytic/Sub409Slicing.lean": [
        "Erdos787Analytic.Sub409Slicing.slicing407",
    ],
    "analytic/Erdos787Analytic/Sub410Iteration.lean": [
        "Erdos787Analytic.Sub410Iteration.kmInput_uncond407",
    ],
    "analytic/Erdos787Analytic/Sub411ArbitraryBox.lean": [
        "Erdos787Analytic.Sub411ArbitraryBox.arbitrary_box_step407",
    ],
    "analytic/Erdos787Analytic/Sub412KMFinal.lean": [
        "Erdos787Analytic.Sub412KMFinal.exists_KMInput412",
    ],
    "analytic/Erdos787Analytic/Sub413HsmallTest.lean": [
        "Erdos787Analytic.Sub413HsmallTest.hsmall_false_AP413",
        "Erdos787Analytic.Sub413HsmallTest.weightedAt413_of_midpointDensity",
    ],
    "analytic/Erdos787Analytic/Sub414WeightedRge2.lean": [
        "Erdos787Analytic.Sub414WeightedRge2.weightedAt_rge2_413",
    ],
    "analytic/Erdos787Analytic/Sub415WeightedFourier.lean": [
        "Erdos787Analytic.Sub415WeightedFourier.weightedAt413_of_Hfourier413",
    ],
    "analytic/Erdos787Analytic/Sub416WeightedCheck.lean": [
        "Erdos787Analytic.Sub416WeightedCheck.unconditional_except_tripletau416",
    ],
    "analytic/Erdos787Analytic/Sub417SignedMain.lean": [
        "Erdos787Analytic.Sub417SignedMain.signedMain257_discharge416",
    ],
    "analytic/Erdos787Analytic/Sub418TripleTau.lean": [
        "Erdos787Analytic.Sub418TripleTau.weightedAt416_of_avgPair",
    ],
    "analytic/Erdos787Analytic/Sub419CoreS.lean": [
        "Erdos787Analytic.Sub419CoreS.coreS419_of_inside419",
    ],
    "analytic/Erdos787Analytic/Sub420Propagate.lean": [
        "Erdos787Analytic.Sub420Propagate.avgPair419_of_r1",
    ],
    "analytic/Erdos787Analytic/Sub421AvgPair1.lean": [
        "Erdos787Analytic.Sub421AvgPair1.avgPair_r1_produced419",
    ],
    "analytic/Erdos787Analytic/Sub422InsideHunt.lean": [
        "Erdos787Analytic.Sub422InsideHunt.re_inside_ge_neg_main0_422",
    ],
    "analytic/Erdos787Analytic/Sub423Decay.lean": [
        "Erdos787Analytic.Sub423Decay.B1sum422_mul_eq",
    ],
    "analytic/Erdos787Analytic/Sub424Kernel.lean": [
        "Erdos787Analytic.Sub424Kernel.signedRe422_of_inside424",
    ],
    "analytic/Erdos787Analytic/Sub425Inside424.lean": [
        "Erdos787Analytic.Sub425Inside424.inside424_discharge425_of_Linf425",
    ],
    "analytic/Erdos787Analytic/Sub426Window425.lean": [
        "Erdos787Analytic.Sub426Window425.fixed_window",
    ],
    "analytic/Erdos787Analytic/Sub427Drop425.lean": [
        "Erdos787Analytic.Sub427Drop425.endpoint_of_rescue",
    ],
    "analytic/Erdos787Analytic/Sub428Delete425.lean": [
        "Erdos787Analytic.Sub428Delete425.rescue_of_escape",
    ],
    "analytic/Erdos787Analytic/Sub429Obstruction425.lean": [
        "Erdos787Analytic.Sub429Obstruction425.weak_fails",
    ],
    "analytic/Erdos787Analytic/Sub430Logic429.lean": [
        "Erdos787Analytic.Sub430Logic429.equivalent_targets",
    ],
    "analytic/Erdos787Analytic/Sub431Faces429.lean": [
        "Erdos787Analytic.Sub431Faces429.joint_majority",
        "Erdos787Analytic.Sub431Faces429.light_roots",
    ],
    "analytic/Erdos787Analytic/Sub432WFamily.lean": [
        "Erdos787Analytic.Sub432WFamily.obstruction432",
    ],
    "analytic/Erdos787Analytic/Sub433AntiW.lean": [
        "Erdos787Analytic.Sub433AntiW.antiW432",
    ],
    "analytic/Erdos787Analytic/Sub434Parallelogram.lean": [
        "Erdos787Analytic.Sub434Parallelogram.centre_parallelogram",
    ],
    "analytic/Erdos787Analytic/Sub435Gram435.lean": [
        "Erdos787Analytic.Sub435Gram435.weighted_pivot",
    ],
    "analytic/Erdos787Analytic/Sub436Prefix435.lean": [
        "Erdos787Analytic.Sub436Prefix435.grid_to_set",
    ],
    "analytic/Erdos787Analytic/Sub437Scaled435.lean": [
        "Erdos787Analytic.Sub437Scaled435.endpoint",
    ],
    "analytic/Erdos787Analytic/Sub438Trim.lean": [
        "Erdos787Analytic.Sub438Trim.trim438",
    ],
    "analytic/Erdos787Analytic/Sub439C2Audit.lean": [
        "Erdos787Analytic.Sub439C2Audit.c2_gain438",
    ],
    "analytic/Erdos787Analytic/Sub440Config.lean": [
        "Erdos787Analytic.Sub440Config.config438_of_count",
    ],
    "analytic/Erdos787Analytic/Sub441GraphInd.lean": [
        "Erdos787Analytic.Sub441GraphInd.two_sided438",
    ],
    "analytic/Erdos787Analytic/Sub443Sampler.lean": [
        "Erdos787Analytic.Sub443Sampler.sampler442",
    ],
    "analytic/Erdos787Analytic/Sub444Assembly.lean": [
        "Erdos787Analytic.Sub444Assembly.gain442",
    ],
    "analytic/Erdos787Analytic/Sub445G2k.lean": [
        "Erdos787Analytic.Sub445G2k.g2k_gain442",
    ],
    "analytic/Erdos787Analytic/Sub446Cor.lean": [
        "Erdos787Analytic.Sub446Cor.cor442_proved",
    ],
    "analytic/Erdos787Analytic/Sub447Scales.lean": [
        "Erdos787Analytic.Sub447Scales.initial442",
        "Erdos787Analytic.Sub447Scales.gamma442",
    ],
    "analytic/Erdos787Analytic/Sub448Recentre.lean": [
        "Erdos787Analytic.Sub448Recentre.gain442c448",
    ],
    "analytic/Erdos787Analytic/Sub449OutSpan.lean": [
        "Erdos787Analytic.Sub449OutSpan.outspan448_core",
    ],
    "analytic/Erdos787Analytic/Sub450RankStep.lean": [
        "Erdos787Analytic.Sub450RankStep.rankstep448442",
    ],
    "analytic/Erdos787Analytic/Sub451Pair442.lean": [
        "Erdos787Analytic.Sub451Pair442.pair442448_of_outspan448",
    ],
    "analytic/Erdos787Analytic/Sub452Sampler438.lean": [
        "Erdos787Analytic.Sub452Sampler438.sampler438c_proof452",
    ],
    "analytic/Erdos787Analytic/Sub453Coset.lean": [
        "Erdos787Analytic.Sub453Coset.cor452_of_smoothDev452",
    ],
    "analytic/Erdos787Analytic/Sub454Final.lean": [
        "Erdos787Analytic.Sub454Final.config452_final",
    ],
    "analytic/Erdos787Analytic/Sub455Init.lean": [
        "Erdos787Analytic.Sub455Init.init452_proof455",
    ],
    "analytic/Erdos787Analytic/Sub456OutSpan.lean": [
        "Erdos787Analytic.Sub456OutSpan.outspanDev455",
    ],
    "analytic/Erdos787Analytic/Sub457Iter.lean": [
        "Erdos787Analytic.Sub457Iter.iter452_construction455",
    ],
    "analytic/Erdos787Analytic/Sub458OutSpan.lean": [
        "Erdos787Analytic.Sub458OutSpan.outspanDev458",
    ],
    "analytic/Erdos787Analytic/Sub459Width.lean": [
        "Erdos787Analytic.Sub459Width.vol458",
    ],
    "analytic/Erdos787Analytic/Sub460Terminal.lean": [
        "Erdos787Analytic.Sub460Terminal.terminal455_production458",
    ],
    "analytic/Erdos787Analytic/Sub461Iter.lean": [
        "Erdos787Analytic.Sub461Iter.iter460_construction",
    ],
    "analytic/Erdos787Analytic/Sub462Final.lean": [
        "Erdos787Analytic.Sub462Final.config460_final",
    ],
    "analytic/Erdos787Analytic/Sub463LayerCake.lean": [
        "Erdos787Analytic.Sub463LayerCake.tauE460",
    ],
    "analytic/Erdos787Analytic/Sub464Final.lean": [
        "Erdos787Analytic.Sub464Final.config464_final",
    ],
    "analytic/Erdos787Analytic/Sub465LayerCake.lean": [
        "Erdos787Analytic.Sub465LayerCake.tauE464",
    ],
    "analytic/Erdos787Analytic/Sub466Dichotomy.lean": [
        "Erdos787Analytic.Sub466Dichotomy.dichotomy464",
    ],
    "analytic/Erdos787Analytic/Sub467Terminal.lean": [
        "Erdos787Analytic.Sub467Terminal.terminal464",
    ],
    "analytic/Erdos787Analytic/Sub468Final.lean": [
        "Erdos787Analytic.Sub468Final.config464_final2",
    ],
    "analytic/Erdos787Analytic/Sub469Terminal.lean": [
        "Erdos787Analytic.Sub469Terminal.terminal464",
    ],
    "analytic/Erdos787Analytic/Sub470Final.lean": [
        "Erdos787Analytic.Sub470Final.config464_final",
        "Erdos787Analytic.Sub470Dichotomy.dichotomy464b",
    ],
    "analytic/Erdos787Analytic/Sub471Sampler.lean": [
        "Erdos787Analytic.Sub471Sampler.outspanDev471_of_inSumBound471",
        "Erdos787Analytic.Sub471Sampler.not_c471_zmod2_ge_one",
        "Erdos787Analytic.Sub471Sampler.not_d471_zmod2_ge_two",
        "Erdos787Analytic.Sub471Sampler.not_nuHat464_transversal471",
    ],
    "analytic/Erdos787Analytic/Sub472Stepspec.lean": [
        "Erdos787Analytic.Sub472Stepspec.shadow_coherence471",
    ],
    "analytic/Erdos787Analytic/Sub473Coset.lean": [
        "Erdos787Analytic.Sub473Coset.not_inSpanCoset464471",
    ],
    "analytic/Erdos787Analytic/Sub474Vol.lean": [
        "Erdos787Analytic.Sub474Vol.volStep471_proved",
        "Erdos787Analytic.Sub474Vol.not_volStep460_zmod4_471",
    ],
    "analytic/Erdos787Analytic/Sub475TauE.lean": [
        "Erdos787Analytic.Sub475TauE.not_tauE471",
        "Erdos787Analytic.Sub475TauE.tauE460_of_ratio471",
    ],
    "analytic/Erdos787Analytic/Sub477Equip.lean": [
        "Erdos787Analytic.Sub477Equip.equip_alpha_independent476",
        "Erdos787Analytic.Sub477Equip.not_alphaIndependent476",
    ],
    "analytic/Erdos787Analytic/Sub478Parseval.lean": [
        "Erdos787Analytic.Sub478Parseval.parsevalCentred476",
    ],
    "analytic/Erdos787Analytic/Sub479KM.lean": [
        "Erdos787Analytic.Sub479KM.weightedAt_of_km_fibreLoss476",
        "Erdos787Analytic.Sub479KM.terminal460_of_constTests476",
    ],
    "analytic/Erdos787Analytic/Sub480Sharp.lean": [
        "Erdos787Analytic.Sub480Sharp.not_alphaIndependent476",
    ],
    "analytic/Erdos787Analytic/Sub481Ledger.lean": [
        "Erdos787Analytic.Sub481Ledger.config_not_reachable476",
        "Erdos787Analytic.Sub481Ledger.emax13_476",
    ],
    "analytic/Erdos787Analytic/Sub483Dd.lean": [
        "Erdos787Analytic.Sub483Dd.false_of_retained_configD",
    ],
    "analytic/Erdos787Analytic/Sub484Mass.lean": [
        "Erdos787Analytic.Sub484Mass.equip_half_gap482",
        "Erdos787Analytic.Sub484Mass.mass_equip_of_relClose482",
    ],
    "analytic/Erdos787Analytic/Sub485Prodcond.lean": [
        "Erdos787Analytic.Sub485Prodcond.not_prodCond482",
    ],
    "analytic/Erdos787Analytic/Sub486Fibre.lean": [
        "Erdos787Analytic.Sub486Fibre.weightedAt_of_disc482",
        "Erdos787Analytic.Sub486Fibre.not_fibreLoss476_482",
    ],
    "analytic/Erdos787Analytic/Sub487Rowl2.lean": [
        "Erdos787Analytic.Sub487Rowl2.no_improved482",
        "Erdos787Analytic.Sub487Rowl2.cs_single482",
    ],
    "analytic/Erdos787Analytic/Sub488Sub201.lean": [
        "Erdos787Analytic.Sub488Sub201.g787_lower_bound483",
    ],
    "analytic/Erdos787Analytic/Sub489Paley.lean": [
        "Erdos787Analytic.Sub489Paley.scaled_alphaIndependent_483",
        "Erdos787Analytic.Sub489Paley.centred482_zero_483",
    ],
    "analytic/Erdos787Analytic/Sub490Weighted.lean": [
        "Erdos787Analytic.Sub490Weighted.exists_C_kf0_weightedAt483",
    ],
    "analytic/Erdos787Analytic/Sub491Reach.lean": [
        "Erdos787Analytic.Sub491Reach.not_outSpanDev452_482",
    ],
    "analytic/Erdos787Analytic/Sub492Bent.lean": [
        "Erdos787Analytic.Sub492Bent.not_gainAbs483",
        "Erdos787Analytic.Sub492Bent.no_pointwise_upper483",
    ],
    "analytic/Erdos787Analytic/Sub493First.lean": [
        "Erdos787Analytic.Sub493First.exists_C_kf0_weightedAt484",
        "Erdos787Analytic.Sub493First.firstMoment_produced_of_uniform484",
    ],
    "analytic/Erdos787Analytic/Sub494R0.lean": [
        "Erdos787Analytic.Sub494R0.exists_countingInputProd233R0_eventual484",
    ],
    "analytic/Erdos787Analytic/Sub495Gain.lean": [
        "Erdos787Analytic.Sub495Gain.not_prodCond484",
    ],
    "analytic/Erdos787Analytic/Sub496Gap.lean": [
        "Erdos787Analytic.Sub496Gap.exists_C_kf0_weightedAt484",
        "Erdos787Analytic.Sub496Gap.not_gapFibre247_S7",
    ],
    "analytic/Erdos787Analytic/Sub497Hno.lean": [
        "Erdos787Analytic.Sub497Hno.exists_kf0_weightedAt484",
    ],
    "analytic/Erdos787Analytic/Sub498Fibreuni.lean": [
        "Erdos787Analytic.Sub498Fibreuni.fibreUniformK_of_gapContain485",
        "Erdos787Analytic.Sub498Fibreuni.countingInputProd233_of_gapContain485",
    ],
    "analytic/Erdos787Analytic/Sub499Sampler.lean": [
        "Erdos787Analytic.Sub499Sampler.exists_kf0_weightedAt485",
        "Erdos787Analytic.Sub499Sampler.yTransfer485_of_uniform485",
    ],
    "analytic/Erdos787Analytic/Sub500Inside.lean": [
        "Erdos787Analytic.Sub500Inside.inside424_of_km_spectral485",
    ],
    "analytic/Erdos787Analytic/Sub501Ytransfer.lean": [
        "Erdos787Analytic.Sub501Ytransfer.exists_kf0_weightedAt_of_partition485",
        "Erdos787Analytic.Sub501Ytransfer.containment_bounds_do_not_discharge485",
    ],
    "analytic/Erdos787Analytic/Sub502Ysearch.lean": [
        "Erdos787Analytic.Sub502Ysearch.not_yTransfer485",
    ],
    "analytic/Erdos787Analytic/Sub503Transfer.lean": [
        "Erdos787Analytic.Sub503Transfer.uniformIntZ_of_uniformZMod486",
    ],
    "analytic/Erdos787Analytic/Sub504Equi.lean": [
        "Erdos787Analytic.Sub504Equi.relCoeff_bohr_eq_zero486",
        "Erdos787Analytic.Sub504Equi.sum_out_rel_sq_le486",
    ],
    "analytic/Erdos787Analytic/Sub505Basis.lean": [
        "Erdos787Analytic.Sub505Basis.exists_basis486",
    ],
    "analytic/Erdos787Analytic/Sub506Gap.lean": [
        "Erdos787Analytic.Sub506Gap.bohr_sup_gap486",
        "Erdos787Analytic.Sub506Gap.bohr_sup_gap486_regular_loss",
    ],
    "analytic/Erdos787Analytic/Sub507Uniform.lean": [
        "Erdos787Analytic.Sub507Uniform.uniformZMod486",
        "Erdos787Analytic.Sub507Uniform.weightedAt486_of_equip",
    ],
    "analytic/Erdos787Analytic/Sub508Maxrel.lean": [
        "Erdos787Analytic.Sub508Maxrel.maxRel2S487",
        "Erdos787Analytic.Sub508Maxrel.exists_maxRel487",
    ],
    "analytic/Erdos787Analytic/Sub509Assemble.lean": [
        "Erdos787Analytic.Sub509Assemble.bound_of_equip487",
    ],
    "analytic/Erdos787Analytic/Sub510Fibre.lean": [
        "Erdos787Analytic.Sub510Fibre.uniformZModAvg487",
        "Erdos787Analytic.Sub510Fibre.pointwise_fiber_lower_false487",
    ],
    "analytic/Erdos787Analytic/Sub511Defect.lean": [
        "Erdos787Analytic.Sub511Defect.defectAvg486_exists_spectral487",
    ],
    "analytic/Erdos787Analytic/Sub512Uniform2.lean": [
        "Erdos787Analytic.Sub512Uniform2.exists_equip487_not_uniform487_dd198",
    ],
    "analytic/Erdos787Analytic/Sub513Prop.lean": [
        "Erdos787Analytic.Sub513Prop.weightedAt_of_level1_propagation488",
    ],
    "analytic/Erdos787Analytic/Sub514Freiman.lean": [
        "Erdos787Analytic.Sub514Freiman.freimanZ_of_dimLemma488",
        "Erdos787Analytic.Sub514Freiman.freiman_gapContain485_modulo_equid488",
    ],
    "analytic/Erdos787Analytic/Sub515Dom.lean": [
        "Erdos787Analytic.Sub515Dom.paired_scales488",
        "Erdos787Analytic.Sub515Dom.config488_of_paired",
    ],
    "analytic/Erdos787Analytic/Sub516Ssv.lean": [
        "Erdos787Analytic.Sub516Ssv.not_uniformInt488",
        "Erdos787Analytic.Sub516Ssv.yTransfer488",
    ],
    "analytic/Erdos787Analytic/Sub517Stanley.lean": [
        "Erdos787Analytic.Sub517Stanley.not_uniform488",
        "Erdos787Analytic.Sub517Stanley.not_yTransfer488",
    ],
    "analytic/Erdos787Analytic/Sub518Evens.lean": [
        "Erdos787Analytic.Sub518Evens.yTransfer_of_freiman488489",
        "Erdos787Analytic.Sub518Evens.false_of_midpointClosed489",
    ],
    "analytic/Erdos787Analytic/Sub519Dom2.lean": [
        "Erdos787Analytic.Sub519Dom2.sameCentre_dom489",
        "Erdos787Analytic.Sub519Dom2.config489_of_sameCentre",
    ],
    "analytic/Erdos787Analytic/Sub520Equi2.lean": [
        "Erdos787Analytic.Sub520Equi2.same_centre_dom438_of_489",
    ],
    "analytic/Erdos787Analytic/Sub521Gapcon.lean": [
        "Erdos787Analytic.Sub521Gapcon.g787_lower_bound489",
        "Erdos787Analytic.Sub521Gapcon.gapContain_of_freiman_equid489",
    ],
    "analytic/Erdos787Analytic/Sub522Freiman2.lean": [
        "Erdos787Analytic.Sub522Freiman2.not_freimanDimLemma488_489",
    ],
    "analytic/Erdos787Analytic/Sub523Cover.lean": [
        "Erdos787Analytic.Sub523Cover.cover490",
    ],
    "analytic/Erdos787Analytic/Sub524Equidpiece.lean": [
        "Erdos787Analytic.Sub524Equidpiece.not_equidPiece_Xpp490",
    ],
    "analytic/Erdos787Analytic/Sub525Dens.lean": [
        "Erdos787Analytic.Sub525Dens.rowCount_ge_489style490",
    ],
    "analytic/Erdos787Analytic/Sub526Equid.lean": [
        "Erdos787Analytic.Sub526Equid.not_equidAtProduced_of_produced490",
    ],
    "analytic/Erdos787Analytic/Sub527Row.lean": [
        "Erdos787Analytic.Sub527Row.row489_of_dens490490",
        "Erdos787Analytic.Sub527Row.sameCentre_dom490_of_dens490",
    ],
    "analytic/Erdos787Analytic/Sub528Equid491.lean": [
        "Erdos787Analytic.Sub528Equid491.equidZMod490_of_hno_janson491",
    ],
    "analytic/Erdos787Analytic/Sub529Dens490.lean": [
        "Erdos787Analytic.Sub529Dens490.trim_kept491_of_fibAvg491",
    ],
    "analytic/Erdos787Analytic/Sub532Suen.lean": [
        "Erdos787Analytic.Sub532Suen.fkg491",
        "Erdos787Analytic.Sub532Suen.exists_noPair_subset491_suen_v2_explicit",
    ],
    "analytic/Erdos787Analytic/Sub533Stage.lean": [
        "Erdos787Analytic.Sub533Stage.stageFailureImpossible491",
        "Erdos787Analytic.Sub533Stage.no_unconditional_scale491",
    ],
    "analytic/Erdos787Analytic/Sub534Suen2.lean": [
        "Erdos787Analytic.Sub534Suen2.bernExp_noEdge_ge4912",
        "Erdos787Analytic.Sub534Suen2.not_janson4912",
    ],
    "analytic/Erdos787Analytic/Sub535Dens490km.lean": [
        "Erdos787Analytic.Sub535Dens490km.kept_mass492_of_KM492",
    ],
    "analytic/Erdos787Analytic/Sub536Moment.lean": [
        "Erdos787Analytic.Sub536Moment.mom489_of_MomentKM492avg",
    ],
    "analytic/Erdos787Analytic/Sub537Km492.lean": [
        "Erdos787Analytic.Sub537Km492.kept_mass_produced_of_variance492",
        "Erdos787Analytic.Sub537Km492.bad_card_le_of_variance492",
    ],
    "analytic/Erdos787Analytic/Sub538Dens489.lean": [
        "Erdos787Analytic.Sub538Dens489.not_dens490_produced493",
    ],
    "analytic/Erdos787Analytic/Sub539Equid.lean": [
        "Erdos787Analytic.Sub539Equid.equidZMod490_of_pullback493",
    ],
    "analytic/Erdos787Analytic/Sub540Moment2.lean": [
        "Erdos787Analytic.Sub540Moment2.diagLB_le493",
        "Erdos787Analytic.Sub540Moment2.diagLB_lt493",
    ],
    "analytic/Erdos787Analytic/Sub541Pull.lean": [
        "Erdos787Analytic.Sub541Pull.nice_to_box_pull",
        "Erdos787Analytic.Sub541Pull.iter407_pull",
    ],
    "analytic/Erdos787Analytic/Sub542Marg.lean": [
        "Erdos787Analytic.Sub542Marg.not_margUpper_fullPiece494",
        "Erdos787Analytic.Sub542Marg.corr_of_margUpperAvg494",
    ],
    "analytic/Erdos787Analytic/Sub543Pullstep.lean": [
        "Erdos787Analytic.Sub543Pullstep.uniformStepPull412",
        "Erdos787Analytic.Sub543Pullstep.km_AP_dichotomy_pull492_uncond",
    ],
    "analytic/Erdos787Analytic/Sub544Equid2.lean": [
        "Erdos787Analytic.Sub544Equid2.equidZMod494",
        "Erdos787Analytic.Sub544Equid2.manyBound_ER494_false494",
    ],
    "analytic/Erdos787Analytic/Sub545Dom.lean": [
        "Erdos787Analytic.Sub545Dom.sameCentre_dom494",
        "Erdos787Analytic.Sub545Dom.config494_of_sameCentre",
    ],
    "analytic/Erdos787Analytic/Sub546Variance.lean": [
        "Erdos787Analytic.Sub546Variance.budget_of_interfaces494",
        "Erdos787Analytic.Sub546Variance.interval_countermodel494",
    ],
    "analytic/Erdos787Analytic/Sub547Rowkept.lean": [
        "Erdos787Analytic.Sub547Rowkept.rowKept494_of_theta495_explicit",
    ],
    "analytic/Erdos787Analytic/Sub548Moment495.lean": [
        "Erdos787Analytic.Sub548Moment495.mom489_of_theta495",
        "Erdos787Analytic.Sub548Moment495.grid_le_of_moment_two_exp495",
    ],
    "analytic/Erdos787Analytic/Sub549Spectral.lean": [
        "Erdos787Analytic.Sub549Spectral.no_spectral_budget495",
        "Erdos787Analytic.Sub549Spectral.fiberDens_eq_avg_fine495",
    ],
    "analytic/Erdos787Analytic/Sub550Moment546.lean": [
        "Erdos787Analytic.Sub550Moment546.momentSpec_of_prefixAdd495",
        "Erdos787Analytic.Sub550Moment546.not_avg_of_row495",
    ],
    "analytic/Erdos787Analytic/Sub551Theta.lean": [
        "Erdos787Analytic.Sub551Theta.discNorm_interval_of_knorm495",
        "Erdos787Analytic.Sub551Theta.not_disc_interval_one_quarter495",
    ],
    "analytic/Erdos787Analytic/Sub552Thin.lean": [
        "Erdos787Analytic.Sub552Thin.thin_eliminated495",
    ],
    "analytic/Erdos787Analytic/Sub553Ledger.lean": [
        "Erdos787Analytic.Sub553Ledger.ledger496",
    ],
    "analytic/Erdos787Analytic/Sub554Thetafalse.lean": [
        "Erdos787Analytic.Sub554Thetafalse.not_thetaInt_den496",
        "Erdos787Analytic.Sub554Thetafalse.not_thetaInt_disc496",
    ],
    "analytic/Erdos787Analytic/Sub555Rowgain.lean": [
        "Erdos787Analytic.Sub555Rowgain.row_gain496",
        "Erdos787Analytic.Sub555Rowgain.rowFail_not_deviation496",
    ],
    "analytic/Erdos787Analytic/Sub556C2gain.lean": [
        "Erdos787Analytic.Sub556C2gain.c2_gain496",
        "Erdos787Analytic.Sub556C2gain.g2k_gain496",
    ],
    "analytic/Erdos787Analytic/Sub557ThetaKM.lean": [
        "Erdos787Analytic.Sub557ThetaKM.density_increment_theta496",
        "Erdos787Analytic.Sub557ThetaKM.kprime_lower_bound496",
    ],
    "analytic/Erdos787Analytic/Sub558Recentre.lean": [
        "Erdos787Analytic.Sub558Recentre.recentre497_false",
        "Erdos787Analytic.Sub558Recentre.c2_successor497",
        "Erdos787Analytic.Sub558Recentre.ledger497",
    ],
    "analytic/Erdos787Analytic/Sub559Iter.lean": [
        "Erdos787Analytic.Sub559Iter.config497_of_gains",
        "Erdos787Analytic.Sub559Iter.exists_config497",
    ],
    "analytic/Erdos787Analytic/Sub560Maxshift.lean": [
        "Erdos787Analytic.Sub560Maxshift.exists_densPiece_gain_of_disc497",
        "Erdos787Analytic.Sub560Maxshift.not_rowKept494_finite497",
    ],
    "analytic/Erdos787Analytic/Sub561Stepspec.lean": [
        "Erdos787Analytic.Sub561Stepspec.inv497_of_succ497",
        "Erdos787Analytic.Sub561Stepspec.config497",
    ],
    "analytic/Erdos787Analytic/Sub562Rowcarrier.lean": [
        "Erdos787Analytic.Sub562Rowcarrier.row_gain497",
        "Erdos787Analytic.Sub562Rowcarrier.countermodel_carrier497",
    ],
    "analytic/Erdos787Analytic/Sub563Endpoint.lean": [
        "Erdos787Analytic.Sub563Endpoint.endpoint498_of_W498",
    ],
    "analytic/Erdos787Analytic/Sub564Rowgainfalse.lean": [
        "Erdos787Analytic.Sub564Rowgainfalse.not_rowGain497_498",
    ],
    "analytic/Erdos787Analytic/Sub565Weighteddef.lean": [
        "Erdos787Analytic.Sub565Weighteddef.weighted498_endpoint",
        "Erdos787Analytic.Sub565Weighteddef.produced_dens_ge_exp800_498",
    ],
    "analytic/Erdos787Analytic/Sub566Weighted498.lean": [
        "Erdos787Analytic.Sub566Weighted498.dense_piece498",
        "Erdos787Analytic.Sub566Weighted498.exists_weightedAt498_of_dichotomy498",
    ],
    "analytic/Erdos787Analytic/Sub567Dyadic.lean": [
        "Erdos787Analytic.Sub567Dyadic.dyadic_intPair498",
    ],
    "analytic/Erdos787Analytic/Sub568Greedy.lean": [
        "Erdos787Analytic.Sub568Greedy.greedy_badClique",
        "Erdos787Analytic.Sub568Greedy.exists_badClique_fibre",
        "Erdos787Analytic.Sub568Greedy.no_goodTuple_k",
        "Erdos787Analytic.Sub568Greedy.residualRows_of_sparseScoreLower",
    ],
    "analytic/Erdos787Analytic/Sub569Step.lean": [
        "RootStep569.one_step569",
        "RootStep569.stepHyp569_of_one_step569",
        "RootStep569.endpoint_unconditional569",
        "RootIter569.endpoint569",
        "RootIter569.config_eventual569",
    ],
    "analytic/Erdos787Analytic/Sub362W270Norm.lean": [
        "Erdos787Analytic.Sub362W270Norm.hW270Norm277_of_334278",
    ],
    "analytic/Erdos787Analytic/Sub363DblEta3.lean": [
        "Erdos787Analytic.Sub363DblEta3.hDblEta277_discharge278",
    ],
    "analytic/Erdos787Analytic/Sub364Roth277.lean": [
        "Erdos787Analytic.Sub364Roth277.hRothInput278_discharge278",
    ],
    "analytic/Erdos787Analytic/Sub169Hp1Midpoint.lean": [
        "Erdos787Analytic.Sub169Hp1Midpoint.final_conditional169",
    ],
    "analytic/Erdos787Analytic/Sub162FuelBound.lean": [
        "Erdos787Analytic.Sub162FuelBound.fuel_bound162",
    ],
    "analytic/Erdos787Analytic/Sub160AlignedIteration.lean": [
        "Erdos787Analytic.Sub160AlignedIteration.iteration160",
    ],
    "analytic/Erdos787Analytic/Sub154FreshGamma.lean": [
        "Sub154FreshGamma.fresh_trichotomy154",
    ],
    "analytic/Erdos787Analytic/Sub156HlogpGap.lean": [
        "Erdos787Analytic.Sub156HlogpGap.not_budget_of_threshold156",
    ],
    "analytic/Erdos787Analytic/Sub148DyadicChain.lean": [
        "Sub148DyadicChain.exists_dyadic_chain148",
        "Sub148DyadicChain.length_vs_ell148",
    ],
    "analytic/Erdos787Analytic/BohrSets.lean": [
        "Erdos787Analytic.bohrSet",
        "Erdos787Analytic.mem_bohrSet",
        "Erdos787Analytic.zero_mem_bohrSet",
        "Erdos787Analytic.bohrSet_mono",
        "Erdos787Analytic.neg_mem_bohrSet",
        "Erdos787Analytic.add_mem_bohrSet",
        "Erdos787Analytic.sum_mem_bohrSet",
        "Erdos787Analytic.IsRegularBohr",
        "Erdos787Analytic.norm_exp_mul_I_sub_one_le",
        "Erdos787Analytic.norm_sub_le_abs_arg_sub",
        "Erdos787Analytic.argBin",
        "Erdos787Analytic.abs_arg_sub_le_of_argBin_eq",
        "Erdos787Analytic.pow_card_mul_le_card_bohrSet",
        "Erdos787Analytic.norm_avg_char_sub_one_le",
        "Erdos787Analytic.sum_norm_mul_norm_fourier_le",
    ],
    "analytic/Erdos787Analytic/BohrCovering.lean": [
        "Erdos787Analytic.abs_arg_le",
        "Erdos787Analytic.card_bohrSet_two_mul_le",
        "Erdos787Analytic.IsUpperRegularBohr",
        "Erdos787Analytic.exists_bohrSet_ratio_max",
        "Erdos787Analytic.exp_le_one_add_two_mul",
        "Erdos787Analytic.card_bohrSet_dilate_le_of_ratio_max",
        "Erdos787Analytic.card_bohrSet_le_mul_card_bohrSet_half",
    ],
    "analytic/Erdos787Analytic/BohrRegular.lean": [
        "Erdos787Analytic.CoversIcc",
        "Erdos787Analytic.exists_minimal_cover",
        "Erdos787Analytic.multiplicity_le_two_of_minimal",
        "Erdos787Analytic.evenOddList",
        "Erdos787Analytic.mem_evenOddList",
        "Erdos787Analytic.sum_evenOddList",
        "Erdos787Analytic.head_disjoint",
        "Erdos787Analytic.disjoint_evenOddList",
        "Erdos787Analytic.sub_le_sum_length_of_cover",
        "Erdos787Analytic.exists_disjoint_subfamily_total_ge_half",
        "Erdos787Analytic.prod_le_ratio_of_disjoint",
        "Erdos787Analytic.two_thirds_mul_le_log_one_add",
        "Erdos787Analytic.log_ten_lt",
        "Erdos787Analytic.exists_isRegularBohr_dilate",
    ],
    "analytic/Erdos787Analytic/FourierSmoothing.lean": [
        "Erdos787Analytic.norm_sub_translate_le",
        "Erdos787Analytic.norm_sub_translate_conv_iter_le",
        "Erdos787Analytic.norm_sub_translate_conv_iter_le_split",
        "Erdos787Analytic.norm_avg_sub_translate_conv_iter_le",
    ],
    "analytic/Erdos787Analytic/RelativeChang.lean": [
        "Erdos787Analytic.card_mul_sq_le_relative",
        "Erdos787Analytic.exists_dissociated_span_relative",
    ],
    "analytic/Erdos787Analytic/RelativeEntropy.lean": [
        "Erdos787Analytic.IsDissociatedWrt",
        "Erdos787Analytic.avg_exp_sum_le_of_dissociated",
        "Erdos787Analytic.sum_sq_le_of_isDissociatedWrt",
        "Erdos787Analytic.card_mul_sq_le_of_isDissociatedWrt",
    ],
    "analytic/Erdos787Analytic/RelativeCloseness.lean": [
        "Erdos787Analytic.norm_prod_sub_one_le",
        "Erdos787Analytic.exists_subset_add_eq_sum_of_maximal_dissociated",
        "Erdos787Analytic.norm_sub_one_le_of_rep",
        "Erdos787Analytic.exists_dissociated_bohr_closeness_relative",
    ],
    "analytic/Erdos787Analytic/RelativeMeasure.lean": [
        "Erdos787Analytic.IsDissociatedWrtMeasure",
        "Erdos787Analytic.avg_exp_sum_le_of_isDissociatedMeasure",
        "Erdos787Analytic.sum_sq_le_of_isDissociatedMeasure",
        "Erdos787Analytic.card_mul_sq_le_of_isDissociatedMeasure",
        "Erdos787Analytic.sum_weighted_riesz_le_of_dissociatedModulo",
        "Erdos787Analytic.isDissociatedMeasure_log_two_of_dissociatedModulo",
        "Erdos787Analytic.IsDissociatedModulo",
        "Erdos787Analytic.exists_maximal_isDissociatedModulo",
        "Erdos787Analytic.exists_rep_modulo_of_maximal",
    ],
    "analytic/Erdos787Analytic/BohrWeight.lean": [
        "Erdos787Analytic.probDensity",
        "Erdos787Analytic.convProb",
        "Erdos787Analytic.iterConvProb",
        "Erdos787Analytic.sum_probDensity",
        "Erdos787Analytic.sum_convProb",
        "Erdos787Analytic.sum_iterConvProb",
        "Erdos787Analytic.iterConvProb_bohr_support",
        "Erdos787Analytic.weightFourier",
        "Erdos787Analytic.weightFourier_convProb",
        "Erdos787Analytic.weightFourier_iterConvProb",
        "Erdos787Analytic.norm_weightFourier_le_one",
        "Erdos787Analytic.weightFourier_neg",
        "Erdos787Analytic.bohrWeight",
        "Erdos787Analytic.bohrLargeSpec",
        "Erdos787Analytic.mem_bohrLargeSpec",
        "Erdos787Analytic.bohrWeight_nonneg",
        "Erdos787Analytic.sum_bohrWeight",
        "Erdos787Analytic.zero_mem_bohrLargeSpec",
        "Erdos787Analytic.neg_mem_bohrLargeSpec",
        "Erdos787Analytic.bohrWeight_eq_inv_card",
        "Erdos787Analytic.norm_weightFourier_bohrWeight_le",
        "Erdos787Analytic.norm_weightFourier_bohrWeight_le_of_notMem",
        "Erdos787Analytic.norm_sub_one_le_of_mem_bohrLargeSpec",
    ],
    "analytic/Erdos787Analytic/SamplerAverage.lean": [
        "Erdos787Analytic.avg_pow_le_avg_pow",
        "Erdos787Analytic.avg_pow_le_of_subset_avg_pow",
        "Erdos787Analytic.avg_le_exp_mul_of_subset_avg_pow",
        "Erdos787Analytic.sum_weighted_avg_pow_le_of_pointwise",
        "Erdos787Analytic.half_good_avg_pow",
    ],
    "analytic/Erdos787Analytic/SamplerAssembly.lean": [
        "Erdos787Analytic.samplerF",
        "Erdos787Analytic.samplerE",
        "Erdos787Analytic.samplerE_nonneg",
        "Erdos787Analytic.sampler_pointwise_moment",
        "Erdos787Analytic.sum_productWeight_probDensity",
        "Erdos787Analytic.productWeight_probDensity_nonneg",
        "Erdos787Analytic.exists_good_shift_set",
        "Erdos787Analytic.samplerEmp",
        "Erdos787Analytic.samplerEmp_shift",
        "Erdos787Analytic.abs_samplerEmp_sub_samplerF_le",
        "Erdos787Analytic.samplerF_shift_le",
        "Erdos787Analytic.avg_samplerF_shift_le",
        "Erdos787Analytic.avg_samplerF_iterate_le",
        "Erdos787Analytic.tuple_avg_samplerF_le",
        "Erdos787Analytic.defect_mass_ge",
        "Erdos787Analytic.densityOfSubset_eq_card_mul_probDensity",
        "Erdos787Analytic.convExp_densityOfSubset_apply",
        "Erdos787Analytic.convExp_assoc",
        "Erdos787Analytic.tuple_avg_eq_convExp_reflect",
        "Erdos787Analytic.norm_fourierCoeff_reflect",
        "Erdos787Analytic.samplerF_eq_convExp",
        "Erdos787Analytic.sum_norm_fourierCoeff_samplerF_reflect_le",
        "Erdos787Analytic.tuple_avg_samplerF_eq_pairing",
        "Erdos787Analytic.norm_avg_sub_translate_conv_iter_le_of_close",
        "Erdos787Analytic.sum_norm_fourierCoeff_convExp_reflect_le",
        "Erdos787Analytic.norm_avg_convExp_reflect_sub_le",
        "Erdos787Analytic.a5_smoothed_lower_pointwise",
        "Erdos787Analytic.exists_nat_two_mul_half_pow_le",
        "Erdos787Analytic.a5_smoothed_lower_numeric",
        "Erdos787Analytic.defect_mass_eq_pairing",
        "Erdos787Analytic.a5_smoothed_lower_numeric_inst",
        "Erdos787Analytic.card_ratio_le_exp_ceil_log",
        "Erdos787Analytic.pow_one_add_div_le_three_half",
        "Erdos787Analytic.avg_samplerF_sum_le_of_a5",
        "Erdos787Analytic.avg_samplerF_eq_pairing",
        "Erdos787Analytic.partial_sum_mem_bohrSet",
        "Erdos787Analytic.image_add_partial_subset_bohr",
        "Erdos787Analytic.card_bohrSet_one_add_le",
        "Erdos787Analytic.card_bohrSet_one_add_le_two",
        "Erdos787Analytic.card_image_add_bohr_le_two",
        "Erdos787Analytic.add_mem_bohrSet_of_le",
        "Erdos787Analytic.width_add_le",
        "Erdos787Analytic.goodSet",
        "Erdos787Analytic.one_add_three_eps_div_four_le_of_mem_goodSet",
        "Erdos787Analytic.norm_weighted_variation_le",
        "Erdos787Analytic.avg_one_sub_samplerF_eq_pairing",
        "Erdos787Analytic.weighted_pairing_ge",
        "Erdos787Analytic.smoothed_mass_ge",
        "Erdos787Analytic.convExp_iter_eq_tuple_avg",
        "Erdos787Analytic.smoothed_pairing_ge",
        "Erdos787Analytic.re_convExp_density_nonneg",
        "Erdos787Analytic.pairing_Beker_ge",
        "Erdos787Analytic.tuple_avg_eq_convExp_reflect_neg",
        "Erdos787Analytic.norm_avg_tuple_variation_le",
        "Erdos787Analytic.convExp_density_reflect_isReal",
        "Erdos787Analytic.pairing_Beker_ge_gen",
        "Erdos787Analytic.a5_smoothed_lower_averaged",
        "Erdos787Analytic.le_re_of_mem_highSet",
        "Erdos787Analytic.mem_bohrSet_two_mul_of_mem_image_sub",
        "Erdos787Analytic.hF0_of_pairing_le",
        "Erdos787Analytic.sampler_setup_hsub",
        "Erdos787Analytic.sampler_setup_hiter",
        "Erdos787Analytic.sampler_hiter_of_good_shift",
        "Erdos787Analytic.a5_smoothed_lower_of_setup",
        "Erdos787Analytic.exists_moment_param",
        "Erdos787Analytic.exists_moment_param_a5",
        "Erdos787Analytic.setup_budgets_of_regular",
        "Erdos787Analytic.image_sub_subset_bohr_two_mul",
        "Erdos787Analytic.hF0_of_mass_ge",
        "Erdos787Analytic.sum_probDensity_conv_eq_one",
        "Erdos787Analytic.convExp_density_reflect_re",
        "Erdos787Analytic.mass_superlevel_ge",
        "Erdos787Analytic.double_avg_eq_wmu_mass",
        "Erdos787Analytic.hF0_of_moments",
        "Erdos787Analytic.a5_smoothed_lower_endtoend",
        "Erdos787Analytic.wmu_le_inv_card",
        "Erdos787Analytic.sum_wmu_cube_le",
        "Erdos787Analytic.exists_theta_threshold",
        "Erdos787Analytic.a5_smoothed_lower_of_good_shift_endtoend",
        "Erdos787Analytic.pz_mass_rate_of_cube_le",
        "Erdos787Analytic.moment_dichotomy",
        "Erdos787Analytic.hF0_or_uniform",
        "Erdos787Analytic.one_le_card_support_mul_sum_sq",
        "Erdos787Analytic.card_support_gt_of_uniform",
        "Erdos787Analytic.rate_of_strong_e1",
        "Erdos787Analytic.exists_nu_spec",
        "Erdos787Analytic.three_way_moment_dichotomy",
        "Erdos787Analytic.card_support_ge_inv",
        "Erdos787Analytic.wmu_le_sqrt_sum_sq",
        "Erdos787Analytic.card_image_sub_right_eq",
        "Erdos787Analytic.two_mul_card_div_card_le_of_ratio",
        "Erdos787Analytic.log_two_mul_card_div_card_le_of_ratio",
        "Erdos787Analytic.orbit_compression_budget",
        "Erdos787Analytic.q_glue",
        "Erdos787Analytic.orbit_budget_instantiated",
        "Erdos787Analytic.orbit_budget_instantiated_card_form",
        "Erdos787Analytic.exists_moment_param_bounded",
        "Erdos787Analytic.exists_moment_param_a5_bounded_simplified",
        "Erdos787Analytic.explicit_budget_bound_audit11",
        "Erdos787Analytic.explicit_budget_bound_audit11_log_alpha1",
    ],
    "analytic/Erdos787Analytic/SandersAssembly.lean": [
        "Erdos787Analytic.isDissociatedModulo_of_subset",
        "Erdos787Analytic.exists_dissociatedModulo_card_bound",
        "Erdos787Analytic.exists_clean_bohr_closeness",
        "Erdos787Analytic.exists_dissociated_bohr_closeness_clean",
        "Erdos787Analytic.exists_closeness_of_setup",
    ],
    "analytic/Erdos787Analytic/MidpointCount.lean": [
        "Erdos787Analytic.Sub40Midpoint.fourier_P40_lower",
        "Erdos787Analytic.Sub40Midpoint.exists_sphere_set",
        "Erdos787Analytic.Sub40Midpoint.card_le_P40",
        "Erdos787Analytic.Sub40Midpoint.P40_ge_half_cube_div_of_uniform",
        "Erdos787Analytic.Sub71Midpoint.PInt_dichotomy_L",
        "Erdos787Analytic.Sub71Midpoint.exists_dense_bohrTranslate_int",
        "Erdos787Analytic.Sub92RothZMod.roth_zmod_of_localized_step",
        "Erdos787Analytic.Sub108LocalizedGamma.P40_ge_target_of_localized_uniform108",
        "Erdos787Analytic.Sub110HMCard.P40_ge_div_pow8_target_of_localized_uniform110",
        "Erdos787Analytic.Sub109LocalizedIncrement.localized_dichotomy109",
        "Erdos787Analytic.Sub101Sanders.increment_step_sanders_strong_of_spec_half",
        "Erdos787Analytic.Sub115SandersC.increment_step_sanders_c_of_spec",
        "Erdos787Analytic.Sub126ThirdAlternative.P40_ge_target_of_hU1_and_four_le_card_mul_alpha126",
        "Erdos787Analytic.Sub128IterationFinal.iteration_final128",
        "Erdos787Analytic.Sub133BetaIncrement.localized_beta_dichotomy133",
        "Erdos787Analytic.Sub135DichotomyAssembly.dichotomy135",
        "Erdos787Analytic.Sub136E4Dichotomy.e4_dichotomy136",
        "Erdos787Analytic.Sub137E4Increment.e4_increment_step137",
        "Erdos787Analytic.Sub134RothAssembly.roth_bound_Hlocβ12",
        "Erdos787Analytic.Sub127L2kEnergy.exists_density_ge_increment127",
        "Erdos787Analytic.Sub138LocalizedIncrement.localized_sq_average_ge138",
        "Erdos787Analytic.Sub139GramBound.config_of_gram139",
        "Erdos787Analytic.Sub134RothAssembly128.roth_bound_Hlocβ128",
        "Erdos787Analytic.Sub131BetaIncrement.beta_increment_of_large_coeff",
        "Erdos787Analytic.Sub140TracedIteration.traced_iteration140",
        "Erdos787Analytic.Sub141IncrementStep.increment_step141",
        "Erdos787Analytic.Sub142Equidistribution.hstep142'_holds142",
        "Erdos787Analytic.Sub143TracedTrichotomy.traced_trichotomy143",
        "Erdos787Analytic.Sub144KFactorIncrement.increment_step144",
        "Erdos787Analytic.Sub145L2Error.l2_reaching145",
        "Erdos787Analytic.Sub146SectorSpec.sector_step146",
        "Erdos787Analytic.Sub147StepCount.no_step_bound147",
        "Erdos787Analytic.Sub149SectorIteration.iteration149",
        "Erdos787Analytic.Sub150UntracedSector.sector_step150_untraced",
        "Erdos787Analytic.Sub151GramSpectrum.gram_bound_spectrum151",
        "Erdos787Analytic.Sub152FinalAssembly.final_conditional152",
        "Erdos787Analytic.Sub153Termination.iteration153",
        "Erdos787Analytic.Sub155AltAlpha.alt1_alpha155_strong",
        "Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159",
        "Erdos787Analytic.Sub164Hmlog.config_of_blocks164",
        "Erdos787Analytic.Sub163GramCentred.gram_bound_centred163",
        "Erdos787Analytic.Sub165BlocksBridge.config_with_blocks165",
        "Erdos787Analytic.Sub163GramDichotomy.gram_dichotomy163_or",
        "Erdos787Analytic.Sub172ProdCompare.gram_from_graph172'",
        "Erdos787Analytic.Sub172ProdCompare.prodcompare_refuted172",
        "Erdos787Analytic.Sub176Bonferroni.perIndexCond176",
        "Erdos787Analytic.Sub176Bonferroni.bonferroni176",
        "Erdos787Analytic.embed_midpoint173",
        "Erdos787Analytic.Sub171GraphCount.gram_from_graph171",
    ],
    "analytic/Erdos787Analytic/TuranConflict.lean": [
        "Erdos787Analytic.Sub112LossInsufficient.loss_insufficient",
        "Erdos787Analytic.Sub116RothMultIteration.main_bound_mult",
        "Erdos787Analytic.budget_ineq",
        "Erdos787Analytic.conflict_pairs_ge",
        "Erdos787Analytic.conflict_pairs_ge_of_symmetric",
        "Erdos787Analytic.card_two_nsmul_sub_two_nsmul_le_of_doubling",
        "Erdos787Analytic.exists_intRepCount_ge_of_no_k_sumfree",
        "Erdos787Analytic.ssv46FirstCountingHypotheses_of_no_k_sumfree",
        "Erdos787Analytic.SSV46FirstCountingHypotheses",
        "Erdos787Analytic.exists_fiber_card_ge_div_card_image",
        "Erdos787Analytic.retention_Y2",
        "Erdos787Analytic.sub7_exists_large_rep_projections",
        "Erdos787Analytic.sub7_drc_two_average",
        "Erdos787Analytic.card_sub7RepFirst_eq_intRepCount",
        "Erdos787Analytic.sum_ordRepCount_sq_ge",
        "Erdos787Analytic.no_k_sumfree_mono",
        "Erdos787Analytic.ssv46SecondCounting_general_C",
        "Erdos787Analytic.sub8_popular_extraction_int",
        "Erdos787Analytic.sub8_popular_sum_ge_half",
        "Erdos787Analytic.eq_add_of_freimanIso_map_add_eq",
        "Erdos787Analytic.Sub11Energy.addEnergy_ge_of_no_k_sumfree",
        "Erdos787Analytic.Sub11Energy.sum_repCount_sq_eq_addEnergy",
        "Erdos787Analytic.exists_large_codegree_subset_with_diff_subset",
        "Erdos787Analytic.card_sub_self_mul_card_le_card_add_self_sq",
        "Erdos787Analytic.Sub13Freiman.card_image_eq_card_of_freimanIso",
        "Erdos787Analytic.Sub13Freiman.freimanIso_map_add_iff",
        "Erdos787Analytic.sub12_exists_large_commonNeigh",
        "Erdos787Analytic.sum_sub10IntCodeg_le",
        "Erdos787Analytic.card_popular_le_div",
        "Erdos787Analytic.popular_diff_bound",
        "Erdos787Analytic.exists_codegree_subset_conflict_avg",
        "Erdos787Analytic.sub14_drc_gen",
        "Erdos787Analytic.sub16_pow_mean_le",
        "Erdos787Analytic.sub16_drc_average_mean",
        "Erdos787Analytic.diff_ratio_bound_of_popular_codegree",
        "Erdos787Analytic.card_diff_le_of_popular_common_neighbors",
        "Erdos787Analytic.exists_popular_codegree_subset",
        "Erdos787Analytic.exists_popular_diff_ratio_bound",
        "Erdos787Analytic.card_two_nsmul_sub_two_nsmul_le_of_card_add_self",
        "Erdos787Analytic.bip_drc_gen",
        "Erdos787Analytic.bip_drc_average",
        "Erdos787Analytic.card_add_self_le_of_card_sub_self_le_real",
        "Erdos787Analytic.exists_subset_codegree_iterate",
        "Erdos787Analytic.ratio_bound_of_popular_codegree_algebra",
        "Erdos787Analytic.sum_popular_codegree_le",
        "Erdos787Analytic.diff_ratio_le_of_P_sq_le_sub21",
        "Erdos787Analytic.sum_popular_codegree_eq_sum_deg_sq",
        "Erdos787Analytic.exists_sumfree_subset_of_bad_le",
        "Erdos787Analytic.sub23_second_drc",
        "Erdos787Analytic.sub23_exists_second_round",
        "Erdos787Analytic.sub22_lemma42",
        "Erdos787Analytic.sub22_ssv46_first",
        "Erdos787Analytic.SSV46FirstConclusion_of_no_k_sumfree",
        "Erdos787Analytic.second_application",
        "Erdos787Analytic.second_application_kpow",
        "Erdos787Analytic.sub24_ssv52_diagonal_k",
        "Erdos787Analytic.sub24_ssv52_diagonal",
        "Erdos787Analytic.retention_Y2_diagonal",
        "Erdos787Analytic.second_application_diagonal",
        "Erdos787Analytic.second_application_kpow_diagonal",
        "Erdos787Analytic.Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod",
        "Erdos787Analytic.Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval",
        "Erdos787Analytic.ssv_assembly_second_application",
        "Erdos787Analytic.Sub29Pullback.exists_odd_N_twice",
        "Erdos787Analytic.Sub29Pullback.ssv_embedding_contradiction",
        "Erdos787Analytic.Sub29Pullback.ssv_pullback_contradiction",
        "Erdos787Analytic.card_two_nsmul_sub_two_nsmul_le_real",
        "Erdos787Analytic.ssv_assembly_general_C",
        "Erdos787Analytic.Sub31ZModConfig.exists_midpoint_config_of_density",
        "Erdos787Analytic.Sub31ZModConfig.false_of_seq_density_and_no_sumfree",
        "Erdos787Analytic.Sub31ZModConfig.card_filter_midpointGoodPred_one",
        "Erdos787Analytic.exists_unit_dilation_large_rep_cube",
        "Erdos787Analytic.sum_midpointExt1_eq_sum_rep_two",
        "Erdos787Analytic.assembly_hypotheses_of_threshold_of_Xcard_lower_bound",
        "Erdos787Analytic.Sub36Hext.sub36_hStep_of_energy_ge_sum",
        "Erdos787Analytic.Sub36Hext.sub36_exists_unit_filter_extMul_ge",
        "Erdos787Analytic.sum_ext_eq_sum_rep_two",
        "Erdos787Analytic.exists_assembly_parameters_of_threshold",
        "Erdos787Analytic.exists_odd_N_and_embedding",
        "Erdos787Analytic.exists_embedding_density_ge",
        "Erdos787Analytic.Sub39FinalAssembly.false_of_thresholdData_and_seqExtInput",
        "Erdos787Analytic.Sub39FinalAssembly.scaled_floor_bound_of_thresholdData_of_lt",
        "Erdos787Analytic.Sub38ExtensionEnergy.sub38CounterS7_smallDoubling_not_hEnergy",
        "Erdos787Analytic.Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall",
        "Erdos787Analytic.Sub38ExtensionEnergy.card_add_le_of_freimanIso38",
        "Erdos787Analytic.Sub39FinalAssembly.prod_range_eta_eq",
        "Erdos787Analytic.Sub41GoodPrefixBridge.false_of_thresholdData_and_goodPrefInput",
        "Erdos787Analytic.Sub41GoodPrefixBridge.goodPrefInputFor_of_energyInput",
        "Erdos787Analytic.Sub42PrefixBridge.greedy_or_stageFailure",
        "Erdos787Analytic.Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold",
        "Erdos787Analytic.Sub43ThresholdInstantiation.sub43_raw_bound_of_threshold",
        "Erdos787Analytic.Sub43ThresholdInstantiation.sub43_thresholdData_of_threshold_one1024",
        "Erdos787Analytic.Sub45GoodPrefFloor.scaled_floor_bound_of_thresholdData_of_lt_goodPref",
        "Erdos787Analytic.Sub47StageToThreshold.sub47_exists_thresholdData_of_stageFailureNearAmbientData",
        "Erdos787Analytic.Sub44Propagation.goodPrefEnergyInputFor_of_midAvg44",
        "Erdos787Analytic.collision_reserve_product_lt_of_threshold",
        "Erdos787Analytic.Sub48SortedPrefixes.exists_prefixFamily_two_mul_pow",
        "Erdos787Analytic.Sub53HproduceAssemble.exists_thresholdData_of_Mr_lt_threshold",
        "Erdos787Analytic.sigma44_collision_reserve_product_lt_of_threshold",
        "Erdos787Analytic.Sub49StageCardinals.stageCandidate_A2_of_growth",
        "Erdos787Analytic.Sub51EmbeddingPackage.embedding_package_of_Nle_nat",
        "Erdos787Analytic.exists_stageCount_bounds_and_lower_bounds",
        "Erdos787Analytic.sub55_exists_positive_reduction_subset",
        "Erdos787Analytic.Sub59MidAvgExt.goodPrefEnergyInputFor_of_midAvgExtRep44",
        "Erdos787Analytic.Sub57FinalAssembly.final_conditional_bound",
        "Erdos787Analytic.sub61_hkbig_and_two_le_eventually",
        "Erdos787Analytic.stageCount_A1_of_numeric",
        "Erdos787Analytic.Sub58MidAvgCounterexample.scaling_violation_div",
        "Erdos787Analytic.Sub63QDChoice.qd63_all",
        "Erdos787Analytic.stageCount_A1_refined",
        "Erdos787Analytic.exists_stageCount_and_prefixFamily_bundle_Icc",
        "Erdos787Analytic.Sub64MidAvgZModCounterexample.midAvg44_false_instance",
        "Erdos787Analytic.Sub66IntervalPairEnergy.pairEnergyInt_Icc_ge",
        "Erdos787Analytic.Sub70FinalExt.final_conditional_bound_ext",
        "Erdos787Analytic.Sub69MdblBound.log_Mdbl_le_181",
        "Erdos787Analytic.ruzsa_covering_card_mul_le_card_add",
        "Erdos787Analytic.Sub72FinalExt2.collision_reserve_product_lt_gen_of_logM",
        "Erdos787Analytic.Sub67Bogolyubov.bohrSet_densitySpectrum_sqrt_subset",
        "Erdos787Analytic.exists_nsmul_mem_bohrSet_zmod_root",
        "Erdos787Analytic.Sub73IntervalGoodMid.pairEnergyInt_ge_avg_form",
        "Erdos787Analytic.Sub74ChunkCover.pairEnergyInt_ge_of_chunks_full",
        "Erdos787Analytic.embedding_hExtPkg_of_doubling_Dd",
        "Erdos787Analytic.sub83_k_pow13_le_log_N_of_threshold_le_mul_card",
        "Erdos787Analytic.Sub80HHostDischarge.sub80_hhost_discharge_interval",
        "Erdos787Analytic.Sub79MidAvgExtAssemble.midAvgExt44_of_interfaces",
        "Erdos787Analytic.Sub82EnergyIteration.energy_iteration_P_bound",
        "Erdos787Analytic.Sub89IterationAlphaDep.main_P_bound_AD",
        "Erdos787Analytic.Sub85MidAvgExtAssemble2.midAvgExtRep44_of_interfaces",
        "Erdos787Analytic.Sub77ZModProgressionPairEnergy.pairEnergy38_ge_of_progression",
        "Erdos787Analytic.Sub87IntervalFinal.final_interval_bound",
        "Erdos787Analytic.Sub91SamplerGlue.config_of_product_package",
        "Erdos787Analytic.Sub99SamplerProduct.config_of_sampler",
        "Erdos787Analytic.Sub100TauSequence.not_threshold_of_doubly_exp_gt",
        "Erdos787Analytic.Sub103FinalTauSeq.goodPrefEnergyInputFor_of_tau103",
        "Erdos787Analytic.Sub98BogolyubovDischarge.freiman_containment_unconditional",
        "Erdos787Analytic.Sub56PairEnergyDirect.exists_counterexample",
        "Erdos787Analytic.Sub76Freiman.freiman_containment_of_bogolyubov",
        "Erdos787Analytic.Sub90ExtCounterexample.threshold_consistency",
        "Erdos787Analytic.Sub95PairEnergyMono.pairEnergy38_ge_pairCount95_of_subset_extSet38",
        "Erdos787Analytic.Sub94KernelMax.card_mul_two_mul_le_pairEnergy38_of_quartic",
        "Erdos787Analytic.Sub113HalfSpectrumPerturb.counterexample_perturb",
        "Erdos787Analytic.exists_injective_midpoint_config_of_good_prefixes",
        "Erdos787Analytic.card_filter_ge_half_of_avg_ge",
        "Erdos787Analytic.not_exists_pointwise_bound",
        "Erdos787Analytic.sumN_ge_card_sq_div_card_add",
        "Erdos787Analytic.filter_midpoint_eq_inter_zmod",
        "Erdos787Analytic.exists_assembly_parameters",
    ],
    "analytic/Erdos787Analytic/A5DefectInterface.lean": [
        "Erdos787Analytic.BekerA5Output",
        "Erdos787Analytic.SamplerDefectConclusion",
        "Erdos787Analytic.failure_mean_eq_one_sub_mass",
        "Erdos787Analytic.sampler_defect_of_a5",
        "Erdos787Analytic.a5_output_of_iteration",
        "Erdos787Analytic.sampler_defect_of_iteration",
        "Erdos787Analytic.smoothing_loss_le",
        "Erdos787Analytic.a5_unsmoothed_pairing_lower",
        "Erdos787Analytic.a5_variation_bound_split",
        "Erdos787Analytic.a5_variation_product_bound",
        "Erdos787Analytic.a5_smoothed_pairing_lower",
        "Erdos787Analytic.a5_smoothed_lower_of_fourier",
    ],
    "analytic/Erdos787Analytic/FiniteEntropy.lean": [
        "Erdos787Analytic.entropy",
        "Erdos787Analytic.relEntropy",
        "Erdos787Analytic.relEntropy_nonneg",
        "Erdos787Analytic.entropy_uniform",
        "Erdos787Analytic.entropy_uniform_subsetSums",
        "Erdos787Analytic.log_ge_padé",
        "Erdos787Analytic.binaryKL_deriv_mono",
        "Erdos787Analytic.hasDerivAt_binaryKL",
        "Erdos787Analytic.binaryKL_ge",
        "Erdos787Analytic.log_sum_le_sum",
        "Erdos787Analytic.relEntropy_ge_half_sq_sum_abs_sub",
        "Erdos787Analytic.sq_abs_sum_mul_le_relEntropy",
        "Erdos787Analytic.entropy_le_log_card_sub",
        "Erdos787Analytic.relEntropy_map_le",
        "Erdos787Analytic.relEntropy_subset_uniform",
        "Erdos787Analytic.sq_abs_sum_le_sum_sq_abs_condMean",
        "Erdos787Analytic.sum_mul_entropy_cond_le",
        "Erdos787Analytic.entropy_prod_eq_add_entropy_cond",
        "Erdos787Analytic.entropy_map_le",
        "Erdos787Analytic.entropy_cond_map_le",
        "Erdos787Analytic.sum_mul_entropy_condZ_le",
        "Erdos787Analytic.entropy_map_comp_injective",
        "Erdos787Analytic.entropy_eq_entropy_of_support_subset",
        "Erdos787Analytic.entropy_nonneg",
        "Erdos787Analytic.relEntropy_uniform_eq_log_card_sub_entropy",
        "Erdos787Analytic.sum_sq_ge_one_add_sq_div_card",
    ],
    "analytic/Erdos787Analytic/CoordinateFibers.lean": [
        "Erdos787Analytic.coordMap",
        "Erdos787Analytic.coordKer",
        "Erdos787Analytic.mem_coordKer",
        "Erdos787Analytic.coordMap_add",
        "Erdos787Analytic.coordMap_sub",
        "Erdos787Analytic.fiber_eq_image_ker",
        "Erdos787Analytic.card_fiber_eq_card_ker",
        "Erdos787Analytic.card_image_mul_card_ker",
        "Erdos787Analytic.uniform_pushforward_coordMap",
        "Erdos787Analytic.sum_char_eq_zero_of_exists_mem_ker_ne_one",
        "Erdos787Analytic.exists_mem_ker_ne_one_or_forall_mem_ker_eq_one",
        "Erdos787Analytic.char_eq_of_forall_mem_ker_eq_one",
        "Erdos787Analytic.image_char_on_fiber",
        "Erdos787Analytic.card_image_char_on_fiber",
        "Erdos787Analytic.sum_image_char_eq_zero_on_fiber",
        "Erdos787Analytic.coordKer_snoc_eq_filter",
        "Erdos787Analytic.zero_mem_coordKer",
        "Erdos787Analytic.card_coordKer_eq_card_image_mul_card_coordKer_snoc",
        "Erdos787Analytic.card_image_coordMap_snoc",
    ],
    "analytic/Erdos787Analytic/ChangEntropyIncrement.lean": [
        "Erdos787Analytic.coordMapImage",
        "Erdos787Analytic.coordMapImage_apply",
        "Erdos787Analytic.charImage",
        "Erdos787Analytic.charImage_apply",
        "Erdos787Analytic.filter_coordMapImage",
        "Erdos787Analytic.sum_mul_log_card_coordFiber",
        "Erdos787Analytic.entropy_coordMapImage_charImage_le",
        "Erdos787Analytic.sum_uniformSubset_mul_conj_eq_fourierCoeff",
        "Erdos787Analytic.uniformSubset_nonneg",
        "Erdos787Analytic.sum_uniformSubset_eq_one",
        "Erdos787Analytic.entropy_coordMapImage_charImage_le_uniformSubset",
        "Erdos787Analytic.coordMap_snoc",
        "Erdos787Analytic.coordPairImage",
        "Erdos787Analytic.pairSnocMap",
        "Erdos787Analytic.pairSnocMap_injective",
        "Erdos787Analytic.coordMapPair",
        "Erdos787Analytic.pairSnocMap_comp_joint",
        "Erdos787Analytic.coordNextToPair",
        "Erdos787Analytic.coordNextToPair_injective",
        "Erdos787Analytic.coordNextToPair_comp_coordMapImage",
        "Erdos787Analytic.entropy_joint_eq_entropy_coordMap_snoc",
        "Erdos787Analytic.entropy_coordMapImage_snoc_le_uniformSubset",
        "Erdos787Analytic.log_card_coordKer_snoc",
        "Erdos787Analytic.entropy_coordMapImage_snoc_eq_of_forall_mem_ker",
        "Erdos787Analytic.sum_mul_entropy_charValue_le",
        "Erdos787Analytic.entropy_coordMapImage_snoc_le_sharp_uniformSubset",
        "Erdos787Analytic.prefixFamily",
        "Erdos787Analytic.prefixFamily_castSucc",
        "Erdos787Analytic.prefixFamily_last",
        "Erdos787Analytic.activeFourierTerm",
        "Erdos787Analytic.card_image_coordMap_zero",
        "Erdos787Analytic.snoc_castSucc_self",
        "Erdos787Analytic.activeFourierTerm_castSucc",
        "Erdos787Analytic.entropy_coordMapImage_zero",
        "Erdos787Analytic.entropy_add_sum_activeFourierTerm_le_log_card_image",
        "Erdos787Analytic.log_card_image_sub_entropy_coordMapImage_uniformSubset_le",
        "Erdos787Analytic.sum_activeFourierTerm_le_log_div",
        "Erdos787Analytic.activeIndicator",
        "Erdos787Analytic.sum_activeIndicator_mul_sq_le_log_div",
        "Erdos787Analytic.sum_pair_fiber",
        "Erdos787Analytic.chiSq",
        "Erdos787Analytic.chiSq_add_one",
        "Erdos787Analytic.fiber_r_mul_sum_sq_sub_ge",
        "Erdos787Analytic.subsetProb",
        "Erdos787Analytic.chiSq_snoc_sub_ge",
        "Erdos787Analytic.coordKerSubgroup",
        "Erdos787Analytic.mem_coordKerSubgroup",
        "Erdos787Analytic.charQuotLift",
        "Erdos787Analytic.charQuotLift_mk",
        "Erdos787Analytic.charQuotLift_comp_mk",
        "Erdos787Analytic.exists_coordMap_eq",
        "Erdos787Analytic.coordRep",
        "Erdos787Analytic.coordRep_spec",
        "Erdos787Analytic.quotientEquivImage",
        "Erdos787Analytic.quotientEquivImage_mk",
        "Erdos787Analytic.quotientEquivImage_val_mk",
        "Erdos787Analytic.card_quotient_coordKerSubgroup",
        "Erdos787Analytic.sum_sq_quotient_eq",
        "Erdos787Analytic.fintypeQuotientCoordKerSubgroup",
        "Erdos787Analytic.decidableEqQuotientCoordKerSubgroup",
        "Erdos787Analytic.sum_norm_sq_half_add_le_chiSq_half",
        "Erdos787Analytic.chiSq_snoc_eq_of_forall_mem_ker",
        "Erdos787Analytic.sum_norm_sq_half_le_chiSq_half",
        "Erdos787Analytic.chiSq_add_one_le",
        "Erdos787Analytic.sum_norm_sq_half_le_log_add_chiSq_half",
        "Erdos787Analytic.sum_sq_quotient_eq_chiSq_add_one",
    ],
    "analytic/Erdos787Analytic/Sub570ChangGeneral.lean": [
        "Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general",
        "Erdos787Analytic.card_mul_sq_le_two_mul_log_measure_general",
        "Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_two_add_general",
        "Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_zmod_le_two_mul_log_general",
    ],
    "analytic/Erdos787Analytic/Sub575RetentionStage3.lean": [
        "Erdos787Analytic.RetentionStage3.five_mul_card_div_sixteen_le_capacityW_of_arcBoxes",
        "Erdos787Analytic.RetentionStage3.fourierCoeff_psiAt_eq_psiCoeff",
    ],
    "analytic/Erdos787Analytic/Sub574RetentionStage2.lean": [
        "Erdos787Analytic.RetentionStage2.boxCard_recurrence_of_eta_branches",
        "Erdos787Analytic.RetentionStage2.boxCard_recurrence_of_sqrt_branches",
        "Erdos787Analytic.RetentionStage2.exists_sqrtCharacters",
    ],
    "analytic/Erdos787Analytic/Sub573Retention.lean": [
        "Erdos787Analytic.RetentionFormalize.capacityW_ge_of_recurrence_osc",
        "Erdos787Analytic.RetentionFormalize.exists_dissociated_span_and_chang_bound",
    ],
    "analytic/Erdos787Analytic/Sub572W2W3.lean": [
        "Erdos787Analytic.W2W3Formalize.capacityW_le_of_alphaMid_le",
        "Erdos787Analytic.W2W3Formalize.capacityW_le_four_mul",
        "Erdos787Analytic.W2W3Formalize.card_le_capacityW_le_card_sumFinset",
        "Erdos787Analytic.W2W3Formalize.w3_certificate",
    ],
    "analytic/Erdos787Analytic/Sub571W1.lean": [
        "Erdos787Analytic.W1Formalize.motzkin_straus_ordered",
        "Erdos787Analytic.W1Formalize.w1_bound_target",
        "Erdos787Analytic.W1Formalize.w1_bound",
        "Erdos787Analytic.W1Formalize.w1_bound_of_alpha_le_real",
    ],
    "analytic/Erdos787Analytic/BernsteinChang.lean": [
        "Erdos787Analytic.exp_mul_le_cosh_add_sinh_mul",
        "Erdos787Analytic.SignedSum",
        "Erdos787Analytic.signedSum_zero",
        "Erdos787Analytic.signedSum_subset",
        "Erdos787Analytic.dissociatedSet_of_subset",
        "Erdos787Analytic.signedSum_insert_of_add",
        "Erdos787Analytic.signedSum_insert_of_sub",
        "Erdos787Analytic.not_signedSum_self_of_dissociated_insert",
        "Erdos787Analytic.not_signedSum_neg_self_of_dissociated_insert",
        "Erdos787Analytic.bernPhase",
        "Erdos787Analytic.norm_bernPhase",
        "Erdos787Analytic.norm_mul_bernPhase",
        "Erdos787Analytic.bernFactor",
        "Erdos787Analytic.bernFun",
        "Erdos787Analytic.exp_bern_le_bernFactor",
        "Erdos787Analytic.bernFactor_insert_mul_char",
        "Erdos787Analytic.sum_bernFactor_mul_char_eq_zero",
        "Erdos787Analytic.sum_bernFactor",
        "Erdos787Analytic.sum_exp_bern_le",
        "Erdos787Analytic.exp_avg_le_avg_exp",
        "Erdos787Analytic.bernFun_avg_subset",
        "Erdos787Analytic.sum_norm_sq_fourierCoeff_le_two_mul_log",
        "Erdos787Analytic.card_mul_sq_le_two_mul_log_of_dissociated",
        "Erdos787Analytic.exists_dissociated_span_largeSpectrum_card_le",
    ],
    "analytic/Erdos787Analytic/OneThirteenthCumulative.lean": [
        "Erdos787Analytic.one_thirteenth_cumulative_A174",
        "Erdos787Analytic.one_thirteenth_cumulative_B174",
        "Erdos787Analytic.one_thirteenth_cumulative",
    ],
    "analytic/Erdos787Analytic/FiniteFourier.lean": [
        "Erdos787Analytic.fourierCoeff",
        "Erdos787Analytic.sum_char_mul_conj",
        "Erdos787Analytic.fourier_inversion",
        "Erdos787Analytic.conj_fourierCoeff",
        "Erdos787Analytic.fourier_parseval_complex",
        "Erdos787Analytic.fourier_parseval",
        "Erdos787Analytic.card_largeSpectrum_le",
    ],
    "analytic/Erdos787Analytic/FourierConvolution.lean": [
        "Erdos787Analytic.convExp",
        "Erdos787Analytic.deltaFun",
        "Erdos787Analytic.iterConv",
        "Erdos787Analytic.fourierCoeff_translate",
        "Erdos787Analytic.fourierCoeff_deltaFun",
        "Erdos787Analytic.fourierCoeff_convExp",
        "Erdos787Analytic.fourierCoeff_iterConv",
        "Erdos787Analytic.norm_fourierCoeff_iterConv_le",
    ],
    "analytic/Erdos787Analytic/ChangDissociated.lean": [
        "Erdos787Analytic.DissociatedSet",
        "Erdos787Analytic.dissociatedSet_empty",
        "Erdos787Analytic.sum_mem_span_of_subset",
        "Erdos787Analytic.dissociatedSet_insert_of_not_mem_span",
        "Erdos787Analytic.exists_maximal_dissociated_span",
        "Erdos787Analytic.largeSpectrum_subset_span_maximal_dissociated",
        "Erdos787Analytic.two_pow_card_le_of_dissociated",
        "Erdos787Analytic.card_le_log_two_of_dissociated",
        "Erdos787Analytic.card_mul_sq_le_of_subset_largeSpectrum",
        "Erdos787Analytic.sum_norm_fourierCoeff_subsetSum_le",
        "Erdos787Analytic.densityOfSubset",
        "Erdos787Analytic.norm_densityOfSubset",
        "Erdos787Analytic.parsevalRHS_densityOfSubset",
        "Erdos787Analytic.card_mul_log_le_of_product_bound",
        "Erdos787Analytic.card_le_log_div_log_of_product_bound",
        "Erdos787Analytic.fourierCoeff_densityOfSubset_zero",
        "Erdos787Analytic.norm_fourierCoeff_densityOfSubset_le_one",
        "Erdos787Analytic.product_bound_singleton",
        "Erdos787Analytic.product_bound_pair",
        "Erdos787Analytic.product_bound_of_shift",
        "Erdos787Analytic.shift_le_of_sum_le_two",
        "Erdos787Analytic.sq_sqrt_sub_le_sum_norm_sub_mul",
        "Erdos787Analytic.fourierCoeff_densityOfSubset_apply",
        "Erdos787Analytic.tiltFun",
        "Erdos787Analytic.fourierCoeff_tiltFun_add",
        "Erdos787Analytic.parsevalRHS_tiltFun",
        "Erdos787Analytic.sum_norm_sub_mul_le",
        "Erdos787Analytic.sq_sqrt_sub_le",
        "Erdos787Analytic.fourierCoeff_densityOfSubset_neg",
        "Erdos787Analytic.sum_norm_add_mul_le",
        "Erdos787Analytic.sq_sqrt_sub_le_add",
    ],
}

STAGE_ORDER = ["lean", "witnesses", "sat-farkas", "lattices", "algebra", "calibration"]


def run(cmd, cwd=ROOT):
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        raise RuntimeError(f"Command failed ({res.returncode}): {' '.join(cmd)}")
    return res.stdout.strip()


def audit_standard_axioms(output, require_lines=False):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen_lines = 0
    for line in output.splitlines():
        if "depends on axioms:" in line:
            seen_lines += 1
            raw = line.split("depends on axioms:", 1)[1].strip().strip("[]")
            dependencies = {axiom.strip() for axiom in raw.split(",") if axiom.strip()}
            unexpected = dependencies - allowed
            if unexpected:
                raise RuntimeError(f"Non-standard axiom dependency: {line}")
        elif "does not depend on any axioms" in line:
            seen_lines += 1
    if require_lines and seen_lines == 0:
        raise RuntimeError("Axiom audit produced no #print axioms output.")


def check_lean(lean_modules=None):
    if not shutil.which("lean"):
        raise RuntimeError("`lean` not found in PATH")
    modules = LEAN_MODULES if lean_modules is None else lean_modules
    if lean_modules is None:
        print(f"[1/6] Compiling all {len(modules)} Lean modules and auditing axioms...")
    else:
        print(f"[LEAN] Compiling {len(modules)} selected Lean module(s) and auditing registered axioms...")

    for mod in modules:
        if mod in MATHLIB_LEAN_MODULES:
            check_mathlib_lean(mod)
            continue

        p = os.path.join(ROOT, "proofs", mod)
        with open(p, "r", encoding="utf-8") as f:
            txt = f.read()
        for ln_no, ln in enumerate(txt.splitlines(), 1):
            if re.match(r"^\s*axiom\s+", ln):
                raise RuntimeError(f"Unexpected axiom in {mod}:{ln_no}")
            if re.match(r"^\s*(by\s+)?sorry\b", ln):
                raise RuntimeError(f"Unexpected sorry in {mod}:{ln_no}")
            if "native_decide" in ln and "zero `native_decide`" not in ln:
                raise RuntimeError(f"Unexpected native_decide in {mod}:{ln_no}")
        probes = LEAN_AXIOM_PROBES.get(mod, [])
        if probes:
            with tempfile.TemporaryDirectory() as tmp:
                probe_path = os.path.join(tmp, f"audit_{mod}")
                with open(probe_path, "w", encoding="utf-8") as f:
                    f.write(txt + "\n" + "\n".join(f"#print axioms {thm}" for thm in probes) + "\n")
                out = run(["lean", probe_path])
            audit_standard_axioms(out, require_lines=True)
        else:
            out = run(["lean", p])
            audit_standard_axioms(out)
        print(f"  PASS proofs/{mod}")

    if any(LEAN_AXIOM_PROBES.get(mod) for mod in modules):
        print("  PASS registered theorem axiom probes (only standard Lean axioms)")


def check_mathlib_lean(mod):
    if not shutil.which("lake"):
        raise RuntimeError("`lake` not found in PATH for Mathlib-backed Lean checks")

    source_path = os.path.join(ROOT, "proofs", mod.replace("/", os.sep))
    with open(source_path, "r", encoding="utf-8") as f:
        source = f.read()
    for ln_no, ln in enumerate(source.splitlines(), 1):
        if re.match(r"^\s*axiom\s+", ln):
            raise RuntimeError(f"Unexpected axiom in {mod}:{ln_no}")
        if re.match(r"^\s*(by\s+)?sorry\b", ln):
            raise RuntimeError(f"Unexpected sorry in {mod}:{ln_no}")

    module = MATHLIB_LEAN_MODULES[mod]
    run(["lake", "build", module], cwd=ANALYTIC_LEAN_ROOT)
    probes = LEAN_AXIOM_PROBES.get(mod, [])
    if probes:
        with tempfile.TemporaryDirectory(dir=ANALYTIC_LEAN_ROOT) as tmp:
            probe_path = os.path.join(tmp, "audit.lean")
            with open(probe_path, "w", encoding="utf-8") as f:
                f.write(f"import {module}\n")
                f.write("\n".join(f"#print axioms {thm}" for thm in probes) + "\n")
            out = run(["lake", "env", "lean", probe_path], cwd=ANALYTIC_LEAN_ROOT)
        audit_standard_axioms(out, require_lines=True)
    print(f"  PASS proofs/{mod} (Mathlib target {module})")


def check_witnesses():
    if not shutil.which("g++"):
        raise RuntimeError("`g++` not found in PATH")
    print("[2/6] Compiling C++ dual-exact witness verifier and auditing n = 1..143...")
    # ignore_cleanup_errors: Windows can keep a handle on a just-executed .exe,
    # which makes TemporaryDirectory cleanup raise PermissionError.
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        exe = os.path.join(tmp, "verify_witnesses_143.exe" if os.name == "nt" else "verify_witnesses_143")
        src = os.path.join(ROOT, "code", "verify_witnesses_143.cpp")
        run(["g++", "-O3", "-std=c++17", src, "-o", exe])
        print(" ", run([exe, os.path.join(ROOT, "data", "verified_1_100.txt"), "0"]))
        print(" ", run([exe, os.path.join(ROOT, "data", "verified_100_143.txt"), "1"]))
        # Negative / tamper test: mutate alpha on a witness row and confirm verifier fails
        tampered = os.path.join(tmp, "tampered_witness.txt")
        with open(os.path.join(ROOT, "data", "verified_100_143.txt"), "r", encoding="utf-8") as f:
            first_row = f.readline().split()
        first_row[1] = str(int(first_row[1]) - 1)
        with open(tampered, "w", encoding="utf-8") as f:
            f.write(" ".join(first_row) + "\n")
        res = subprocess.run([exe, tampered, "1"], cwd=ROOT, text=True, capture_output=True)
        if res.returncode == 0:
            raise RuntimeError("Witness verifier failed negative control (accepted tampered witness)!")
        print("  PASS tampered-witness negative control")


def check_sat_farkas():
    if not shutil.which("g++"):
        raise RuntimeError("`g++` not found in PATH")
    print("[3/6] Verifying k=4,5 exact SAT + integer Farkas + DRAT proof pipeline...")
    lib_ext = ".dll" if platform.system().lower().startswith("win") else (".dylib" if platform.system().lower() == "darwin" else ".so")
    gordan_out = os.path.join(tempfile.gettempdir(), f"erdos787_gordan{lib_ext}")
    cmd = ["g++", "-O3", "-shared"]
    if not platform.system().lower().startswith("win"):
        cmd.append("-fPIC")
    cmd.extend([os.path.join(ROOT, "code", "gordan_dll.cpp"), "-o", gordan_out])
    run(cmd)
    py_out = run([sys.executable, os.path.join(ROOT, "code", "solve_k6_pos.py"), "selftest"])
    if "fp_fallbacks=0" not in py_out or "dll_exact=0" in py_out:
        raise RuntimeError(f"Unexpected solve_k6_pos.py selftest output:\n{py_out}")
    print("  PASS solve_k6_pos.py selftest (100% C++ DLL + Python int Farkas + DRAT + tamper test)")

    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        exe = os.path.join(tmp, "k6_pos_solver.exe" if os.name == "nt" else "k6_pos_solver")
        certs = os.path.join(tmp, "cpp_k45_certs.jsonl")
        run(["g++", "-O3", "-std=c++17", "-fopenmp", os.path.join(ROOT, "code", "k6_pos_solver.cpp"), "-o", exe])
        cpp_out = run([exe, "selftest", "--export-certs", certs])
        if "100% __int128 verified" not in cpp_out:
            raise RuntimeError("k6_pos_solver.cpp selftest did not report __int128 verification")
        audit_out = run([sys.executable, os.path.join(ROOT, "code", "solve_k6_pos.py"), "--verify-certs", certs])
        print(f"  PASS code/k6_pos_solver.cpp selftest -> {audit_out}")

    k6_archive = os.path.join(ROOT, "data", "k6_farkas_certs.jsonl.gz")
    if os.path.exists(k6_archive):
        k6_out = run([sys.executable, os.path.join(ROOT, "code", "solve_k6_pos.py"), "--verify-certs", k6_archive])
        if "count=1645192" not in k6_out or "gt8_terms=57001" not in k6_out or "PASS" not in k6_out:
            raise RuntimeError(f"Unexpected k6 certificate audit output:\n{k6_out}")
        print(f"  PASS data/k6_farkas_certs.jsonl.gz -> {k6_out}")


def check_lattices():
    if not shutil.which("g++"):
        raise RuntimeError("`g++` not found in PATH")
    print("[4/6] Compiling and running C++ lattice & finite template executables...")
    cpp_tests = [
        ("ruzsa_lattice_test.cpp", False),
        ("ruzsa_variants_test.cpp", False),
        ("test_templates_and_e7.cpp", False),
        ("test_zero_centered_dd.cpp", False),
        ("attack_k7_and_lattices.cpp", True),
    ]
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        for fname, use_omp in cpp_tests:
            exe = os.path.join(tmp, fname.replace(".cpp", ".exe" if os.name == "nt" else ""))
            cmd = ["g++", "-O3", "-std=c++17"]
            if use_omp:
                cmd.append("-fopenmp")
            cmd.extend([os.path.join(ROOT, "code", fname), "-o", exe])
            run(cmd)
            out = run([exe])
            if "ERROR" in out:
                raise RuntimeError(f"Error string detected in {fname}:\n{out}")
            print(f"  PASS code/{fname}")


def check_algebra():
    print("[5/6] Verifying infinite doubling sequence and closed-form identities...")
    F = [
        -42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42,
    ]
    for d in range(6):
        k = d + 6
        assert len(F) == len(set(F)) == k * k + 3 * k - 11
        if k >= 7:
            assert len(F) > k * k + k + 1
        odds = [-(2 * j + 1) for j in range(k + 2)] + [2 * j + 1 for j in range(k + 2)]
        F = odds + [2 * x for x in F]
    for k in range(1, 7):
        n_jump = k * k + k + 2
        assert 4 * n_jump - 7 == (2 * k + 1) ** 2
    print("  PASS algebraic jump identities and F_0..F_5 doubling sizes")


def check_calibration():
    print("[6/6] Running Ruzsa calibration barrier checks (quotient scaling, cone/Freiman, separators)...")
    out = run([sys.executable, os.path.join(ROOT, "code", "verify_ruzsa_calibration.py")])
    if "'zd_hosts': 7" not in out or "'dd_hosts': 3" not in out or "'layer_cut_cases': 5" not in out:
        raise RuntimeError(f"Unexpected verify_ruzsa_calibration.py output:\n{out}")
    print(f"  PASS code/verify_ruzsa_calibration.py -> {out}")


STAGE_CHECKS = {
    "lean": check_lean,
    "witnesses": check_witnesses,
    "sat-farkas": check_sat_farkas,
    "lattices": check_lattices,
    "algebra": check_algebra,
    "calibration": check_calibration,
}


def parse_args(argv=None):
    parser = argparse.ArgumentParser(
        description="Run the full verification suite, selected stages, or selected Lean modules."
    )
    parser.add_argument(
        "--stage",
        action="append",
        choices=STAGE_ORDER,
        help="verification stage to run; repeat to select multiple stages",
    )
    parser.add_argument(
        "--lean-file",
        action="append",
        choices=LEAN_MODULES,
        metavar="MODULE",
        help="Lean module path relative to proofs/; repeat to select multiple modules",
    )
    return parser.parse_args(argv)


def run_selected_checks(stages=None, lean_files=None):
    """Run selected stages; no selectors preserve the original full suite."""
    stages = stages or []
    lean_files = lean_files or []
    full_suite = not stages and not lean_files

    if full_suite:
        selected_stages = set(STAGE_ORDER)
        selected_lean_files = None
    else:
        selected_stages = set(stages)
        selected_lean_files = list(dict.fromkeys(lean_files)) if lean_files else None
        if selected_lean_files is not None:
            selected_stages.add("lean")

    for stage in STAGE_ORDER:
        if stage not in selected_stages:
            continue
        if stage == "lean":
            check_lean(selected_lean_files)
        else:
            STAGE_CHECKS[stage]()

    if full_suite:
        print("ALL PUBLISH PACKAGE VERIFICATIONS PASSED (EXIT 0).")
    else:
        print("SELECTED VERIFICATIONS PASSED (EXIT 0).")


def main(argv=None):
    args = parse_args(argv)
    run_selected_checks(args.stage, args.lean_file)


if __name__ == "__main__":
    main()
