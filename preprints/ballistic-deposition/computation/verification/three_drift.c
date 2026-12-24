#define main run_two
#include "four_levels.c"
#undef main
int main(void) {
    verify(lower(3,24,85,154,253,11)==28327148457LL);
    return 0;
}
