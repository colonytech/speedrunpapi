# speedrunpapi root makefile — native c11/c++ kernels, epfl verifiers, and proof suites

CC ?= clang
CXX ?= clang++
NVCC ?= nvcc
RV32_CC ?= riscv32-unknown-elf-gcc
CFLAGS_C11 := -O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off
CFLAGS_OPT := -O3
CXXFLAGS_OPT := -O2 -std=c++17
BUILD_DIR := build

EPFL_R1_DIRS := sixteen-depth sixteen-size twenty-depth twenty-size twentythree-depth twentythree-size
EPFL_R1_TOOLS := cutprove psim sop xsim

EPFL_R1_BINS := $(foreach d,$(EPFL_R1_DIRS),$(foreach t,$(EPFL_R1_TOOLS),$(BUILD_DIR)/epfl-r1/$(d)/$(t)))
EPFL_MTM_BINS := $(foreach t,$(EPFL_R1_TOOLS),$(BUILD_DIR)/epfl-mtm/$(t))

.PHONY: all ksat epfl epfl-cuda threshold unit-dials exact-llm apfloat-hw bristol-native \
        audit-ac-math audit-ac-std-float audit-apfloat hardfloat-audit exact-llm-rv32 \
        test clean

all: ksat epfl threshold unit-dials exact-llm apfloat-hw

ksat: $(BUILD_DIR)/c95_subexp_ksat_counter

$(BUILD_DIR)/c95_subexp_ksat_counter: hardware/certificate/c95_subexp_ksat_counter.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_C11) $< -lm -o $@

epfl: $(BUILD_DIR)/epfl-log2/check \
      $(BUILD_DIR)/epfl-r2/log2-depth/check \
      $(BUILD_DIR)/epfl-r2/sin-depth/check_sin \
      $(BUILD_DIR)/epfl-r3/log2-size/check \
      $(BUILD_DIR)/epfl-r3/sin-size/check_sin \
      $(EPFL_R1_BINS) $(EPFL_MTM_BINS)

$(BUILD_DIR)/epfl-log2/check: hardware/epfl-log2/check.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -o $@

$(BUILD_DIR)/epfl-r2/log2-depth/check: hardware/epfl-2027-round2/log2-depth/check.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -lm -o $@

$(BUILD_DIR)/epfl-r2/sin-depth/check_sin: hardware/epfl-2027-round2/sin-depth/check_sin.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -lm -o $@

$(BUILD_DIR)/epfl-r3/log2-size/check: hardware/epfl-2027-round3/log2-size/check.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -lm -o $@

$(BUILD_DIR)/epfl-r3/sin-size/check_sin: hardware/epfl-2027-round3/sin-size/check_sin.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -lm -o $@

epfl-cuda: hardware/epfl-2027-round2/log2-depth/check_cuda.cu hardware/epfl-2027-round3/log2-size/check_cuda.cu
	@mkdir -p $(BUILD_DIR)/epfl-r2/log2-depth $(BUILD_DIR)/epfl-r3/log2-size
	$(NVCC) -O3 hardware/epfl-2027-round2/log2-depth/check_cuda.cu -o $(BUILD_DIR)/epfl-r2/log2-depth/check_cuda
	$(NVCC) -O3 hardware/epfl-2027-round3/log2-size/check_cuda.cu -o $(BUILD_DIR)/epfl-r3/log2-size/check_cuda

$(BUILD_DIR)/epfl-r1/%/cutprove: hardware/epfl-2027-round1/%/cutprove.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -o $@

$(BUILD_DIR)/epfl-r1/%/psim: hardware/epfl-2027-round1/%/psim.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

$(BUILD_DIR)/epfl-r1/%/sop: hardware/epfl-2027-round1/%/sop.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

$(BUILD_DIR)/epfl-r1/%/xsim: hardware/epfl-2027-round1/%/xsim.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

$(BUILD_DIR)/epfl-mtm/cutprove: hardware/epfl-mtm/proof/cutprove.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -lpthread -o $@

$(BUILD_DIR)/epfl-mtm/psim: hardware/epfl-mtm/proof/psim.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

$(BUILD_DIR)/epfl-mtm/sop: hardware/epfl-mtm/proof/sop.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

$(BUILD_DIR)/epfl-mtm/xsim: hardware/epfl-mtm/proof/xsim.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

threshold: $(BUILD_DIR)/bdd_threshold_check

$(BUILD_DIR)/bdd_threshold_check: hardware/threshold/bdd_threshold_check.cpp
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS_OPT) $< -o $@

unit-dials: $(BUILD_DIR)/unit-dials/search4 $(BUILD_DIR)/unit-dials/search5

$(BUILD_DIR)/unit-dials/search4: proofs/unit-dials/src/search4.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

$(BUILD_DIR)/unit-dials/search5: proofs/unit-dials/src/search5.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) $< -o $@

exact-llm: $(BUILD_DIR)/exact-llm/t3.o $(BUILD_DIR)/exact-llm/t3_token.o $(BUILD_DIR)/exact-llm/t3_rv32.o

$(BUILD_DIR)/exact-llm/t3.o: proofs/exact-llm/t3.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) -fPIC -c $< -o $@

$(BUILD_DIR)/exact-llm/t3_token.o: proofs/exact-llm/t3_token.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) -fPIC -c $< -o $@

$(BUILD_DIR)/exact-llm/t3_rv32.o: proofs/exact-llm/t3_rv32.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS_OPT) -fPIC -c $< -o $@

exact-llm-rv32: proofs/exact-llm/rv32/main_rv32.c proofs/exact-llm/t3_rv32.c
	@mkdir -p $(BUILD_DIR)/exact-llm-rv32
	$(RV32_CC) -O2 -march=rv32im -mabi=ilp32 proofs/exact-llm/rv32/main_rv32.c proofs/exact-llm/t3_rv32.c -o $(BUILD_DIR)/exact-llm-rv32/main_rv32.elf

apfloat-hw: $(BUILD_DIR)/uf_hw

$(BUILD_DIR)/uf_hw: hardware/audit/apfloat/uf_hw.c
	@mkdir -p $(dir $@)
	$(CC) -O0 -frounding-math $< -lm -o $@

bristol-native: hardware/bristol/native.c
	@mkdir -p $(BUILD_DIR)/bristol
	python3 hardware/bristol/bf2c.py $(BUILD_DIR)/bristol
	$(CC) -O1 -ffp-contract=off -I $(BUILD_DIR)/bristol -o $(BUILD_DIR)/bristol/native hardware/bristol/native.c -lm

# external-sdk hardware audit targets (require vendor headers via AC_TYPES_INC / LLVM_INC / HARDFLOAT_INC)
audit-ac-math: hardware/audit/ac-math/acdiv.cpp hardware/audit/ac-math/qtest.cpp
	@mkdir -p $(BUILD_DIR)/audit-ac-math
	$(CXX) $(CXXFLAGS_OPT) $(AC_TYPES_INC) hardware/audit/ac-math/acdiv.cpp -o $(BUILD_DIR)/audit-ac-math/acdiv
	$(CXX) $(CXXFLAGS_OPT) $(AC_TYPES_INC) hardware/audit/ac-math/qtest.cpp -o $(BUILD_DIR)/audit-ac-math/qtest

audit-ac-std-float: hardware/audit/ac-std-float/acadd.cpp hardware/audit/ac-std-float/acbuiltin.cpp \
                    hardware/audit/ac-std-float/accases.cpp hardware/audit/ac-std-float/acfma.cpp \
                    hardware/audit/ac-std-float/achost.cpp hardware/audit/ac-std-float/actb.cpp \
                    hardware/audit/ac-std-float/aczero.cpp
	@mkdir -p $(BUILD_DIR)/audit-ac-std-float
	for src in $^; do \
		base=$$(basename "$$src" .cpp); \
		$(CXX) $(CXXFLAGS_OPT) $(AC_TYPES_INC) "$$src" -o "$(BUILD_DIR)/audit-ac-std-float/$$base"; \
	done

audit-apfloat: hardware/audit/apfloat/apf.cpp hardware/audit/apfloat/issue_underflow.cpp \
               hardware/audit/apfloat/uf_cases.cpp hardware/audit/apfloat/uf_strings.cpp
	@mkdir -p $(BUILD_DIR)/audit-apfloat
	for src in $^; do \
		base=$$(basename "$$src" .cpp); \
		$(CXX) $(CXXFLAGS_OPT) $(LLVM_INC) "$$src" $(LLVM_LIBS) -o "$(BUILD_DIR)/audit-apfloat/$$base"; \
	done

hardfloat-audit: hardware/certificate/hardfloat/stage1/harness.cpp hardware/certificate/hardfloat/stage2/anchor/anchor.cpp
	@mkdir -p $(BUILD_DIR)/hardfloat
	$(CXX) $(CXXFLAGS_OPT) $(HARDFLOAT_INC) hardware/certificate/hardfloat/stage1/harness.cpp -o $(BUILD_DIR)/hardfloat/harness
	$(CXX) $(CXXFLAGS_OPT) $(HARDFLOAT_INC) hardware/certificate/hardfloat/stage2/anchor/anchor.cpp -o $(BUILD_DIR)/hardfloat/anchor

test: all
	./$(BUILD_DIR)/c95_subexp_ksat_counter
	node bin/speedrunpapi.mjs verify-ksat
	node python/src/speedrunpapi/speedrunpapi.mjs verify-ksat
	node --test verifiers/cert/test_softspace_seal.mjs
	node bin/speedrunpapi.mjs check examples/m02-tap-span.math examples/m02-tap-span.result.json
	node bin/speedrunpapi.mjs scan examples/circom_multiplier.r1cs --json >/dev/null

clean:
	rm -rf $(BUILD_DIR)

.PHONY: laws
laws: laws/t3_horner.c laws/t3_horner.inc
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	 cc -std=c11 -Wall -Wextra -Werror -ffp-contract=off -O3 -Ilaws laws/t3_horner.c -o "$$d/o3" -lm; \
	 cc -std=c11 -Wall -Wextra -Werror -ffp-contract=off -O0 -Ilaws laws/t3_horner.c -o "$$d/o0" -lm; \
	 cc -std=c11 -Wall -Wextra -Werror -ffp-contract=off -O2 -DGLEAN_TRUE -Ilaws laws/t3_horner.c -o "$$d/true" -lm; \
	 O3=$$("$$d/o3"); O0=$$("$$d/o0"); TR=$$("$$d/true" 2>"$$d/w.txt"); \
	 test "$$O3" = "$$O0" && test "$$O3" = "$$TR"; \
	 grep -Eq '^[0-9]+ numbers were asked for and 0 of them were wrong$$' "$$d/w.txt"; \
	 echo "$$O3"
