CC ?= cc
CFLAGS ?= -O2 -std=c11 -Wall -Wextra -Wpedantic

stiff: stiff.c
	$(CC) $(CFLAGS) -o $@ stiff.c

selftest: stiff
	./stiff selftest

clean:
	rm -f stiff

.PHONY: selftest clean
