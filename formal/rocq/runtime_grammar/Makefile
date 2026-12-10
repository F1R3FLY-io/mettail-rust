FORMAL_CAPPED_TARGET_HINT := rocq-runtime-grammar
include ../../capped.mk

CoqMakefile: _CoqProject
	coq_makefile -f $< -o $@

ifneq ($(filter clean,$(MAKECMDGOALS)),clean)
-include CoqMakefile
endif

RUNTIME_GRAMMAR_SECURITY_MODULES := \
	RuntimeGrammar.UnaryPostfixPrecedence \
	RuntimeGrammar.CapabilitySeparation \
	RuntimeGrammar.InstalledLanguageAuthority \
	RuntimeGrammar.TheoremChannel \
	RuntimeGrammar.BoundedAdmissionChecker \
	RuntimeGrammar.RholangTheoremService \
	RuntimeGrammar.RegistryModuleClosure \
	RuntimeGrammar.WpdaDispatchPartition \
	RuntimeGrammar.PrefixOpenerUnion \
	RuntimeGrammar.NoAdmitTypeProjection \
	RuntimeGrammar.UnorderedPatternAssignment \
	RuntimeGrammar.StructuralTemplate \
	RuntimeGrammar.InstalledRuntimeBackend \
	RuntimeGrammar.StructuralConstructMatch \
	RuntimeGrammar.WireAdmission \
	RuntimeGrammar.StringLiteralTransducer \
	RuntimeGrammar.HostCapabilityManifest \
	RuntimeGrammar.ModuleProgramStaging \
	RuntimeGrammar.SelfHostingFixedPoint \
	RuntimeGrammar.LanguageCoreProjection \
	RuntimeGrammar.BackendModuleEncapsulation \
	RuntimeGrammar.TaggedReconstructionDispatch \
	RuntimeGrammar.TaggedReconstructionMachine \
	RuntimeGrammar.TaggedReconstructionFastPaths \
	RuntimeGrammar.TypedCoproductEliminators \
	RuntimeGrammar.TaggedNormalizationMachine \
	RuntimeGrammar.SharedTypedAssemblyKernel \
	RuntimeGrammar.TerminalVariantIdentity \
	RuntimeGrammar.GeneratedSemanticAdapter \
	RuntimeGrammar.NativeReflectionCodec \
	RuntimeGrammar.InstalledFltHeadCodec \
	RuntimeGrammar.InstalledFltBindingEnrollment \
	RuntimeGrammar.InstalledFltTermCodec \
	RuntimeGrammar.FusedOccurrenceExecution \
	RuntimeGrammar.BorrowedOccurrenceExecution \
	RuntimeGrammar.InstalledFltArena \
	RuntimeGrammar.KernelPositionalNativeView \
	RuntimeGrammar.KernelOperatorMaterialization \
	RuntimeGrammar.InstalledFltOccurrence \
	RuntimeGrammar.ReflectedParEnvelope \
	RuntimeGrammar.ReflectedHeadEnrollment \
	RuntimeGrammar.ReflectedLocalAssembly \
	RuntimeGrammar.InstalledFltTraversal \
	RuntimeGrammar.InstalledFltUsage \
	RuntimeGrammar.SemanticWorkTransport \
	RuntimeGrammar.InstalledSemanticService \
	RuntimeGrammar.SemanticReceiptTransport \
	RuntimeGrammar.SemanticReceiptWire \
	RuntimeGrammar.SemanticRelationWire \
	RuntimeGrammar.SemanticWireScalar \
	RuntimeGrammar.SemanticResultMerge \
	RuntimeGrammar.SemanticResultPermutation \
	RuntimeGrammar.SemanticChunkComparison \
	RuntimeGrammar.SemanticComparisonLaws \
	RuntimeGrammar.SemanticReceiptOrder \
	RuntimeGrammar.GuardedReplyPublication \
	RuntimeGrammar.OwnedContractCall \
	RuntimeGrammar.SemanticReplyCompletion \
	RuntimeGrammar.SemanticPreparationContext \
	RuntimeGrammar.ExecutableTheoryCore \
	RuntimeGrammar.ExecutableTheoryImage \
	RuntimeGrammar.CollectionComprehension \
	RuntimeGrammar.SemanticTransitionKernel \
	RuntimeGrammar.SemanticPublicationProvenance \
	RuntimeGrammar.AuthoredSourceExecution \
	RuntimeGrammar.AuthoredSourcePublication \
	RuntimeGrammar.FreshnessWorklist \
	RuntimeGrammar.AuthoredTermConstruction \
	RuntimeGrammar.AuthoredSourceImage \
	RuntimeGrammar.SourceEquationSection \
	RuntimeGrammar.SourceEquationCollections \
	RuntimeGrammar.SourceEquationCollectionUniqueness \
	RuntimeGrammar.SourceEquationCarrierDomain \
	RuntimeGrammar.CheckedCostImage \
	RuntimeGrammar.CostSourceAdmission \
	RuntimeGrammar.SourceSignatureMonoidAdmission \
	RuntimeGrammar.QuotientCommitmentBoundary \
	RuntimeGrammar.InstalledFltGraphProjection \
	RuntimeGrammar.SemanticIntrinsics \
	RuntimeGrammar.SemanticIntrinsicSchema \
	RuntimeGrammar.AuthoredRegexRewrites \
	RuntimeGrammar.ReservedIdentifierShadow \
	RuntimeGrammar.SemanticNormalization \
	RuntimeGrammar.DataFreeObservationPolicy \
	RuntimeGrammar.DataFreeWhereConsensus \
	RuntimeGrammar.LookaheadBoundedTraces \
	RuntimeGrammar.InstalledLookaheadEveryTrace \
	RuntimeGrammar.LookaheadOccurrencePaths \
	RuntimeGrammar.EndpointHoles \
	RuntimeGrammar.LookaheadMultiSlot \
	RuntimeGrammar.LookaheadLatentActivation \
	RuntimeGrammar.RunningFills \
	RuntimeGrammar.RegexGsltSyntax \
	RuntimeGrammar.RegexGsltMatch \
	RuntimeGrammar.RegexGsltNullableMachine \
	RuntimeGrammar.RegexGsltSmartMachine \
	RuntimeGrammar.RegexGsltDerivativeMachine \
	RuntimeGrammar.RegexGsltRepeatMachine \
	RuntimeGrammar.RegexGsltSurfaceMachine \
	RuntimeGrammar.RegexGsltNativeAdmission \
	RuntimeGrammar.RegexGsltRepeatAdmission \
	RuntimeGrammar.RegexGsltSearch \
	RuntimeGrammar.RegexGsltReplace \
	RuntimeGrammar.RegexGsltRules \
	RuntimeGrammar.RegexGsltOracle \
	RuntimeGrammar.RegexGsltApplication \
	RuntimeGrammar.HostProfileInertLeaf \
	RuntimeGrammar.InertFieldProjection \
	RuntimeGrammar.HostProfileLifecycle \
	RuntimeGrammar.TypedProjectionRelation \
	RuntimeGrammar.CarrierProjection \
	RuntimeGrammar.CarrierProjectionBinding \
	RuntimeGrammar.SameCarrierCategoryIdentity \
	RuntimeGrammar.CarrierNativeLeafBounds \
	RuntimeGrammar.PredicateReceiptGroups \
	RuntimeGrammar.CarrierRelationWire

all: check-security-kernel

check-security-kernel: $(patsubst RuntimeGrammar.%,theories/%.vo,$(RUNTIME_GRAMMAR_SECURITY_MODULES))
	$(COQCHK) -silent $(COQLIBS_NOML) $(RUNTIME_GRAMMAR_SECURITY_MODULES)

clean::
	@if [ -f CoqMakefile ]; then $(MAKE) -f CoqMakefile clean; fi
	rm -f CoqMakefile CoqMakefile.conf .CoqMakefile.d theories/.*.aux

.PHONY: check-security-kernel clean
